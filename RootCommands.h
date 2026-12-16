// SPDX-License-Identifier: BSD-2-Clause-Patent
// Shared production command path. Included inside the root transport namespace.
// The host harness replaces only MMIO, DMA synchronization, clock and lock primitives.
// One command slot (RootTransportLayout.h): its request list entry, command descriptor and data area.
struct UfsSlot {
  unsigned index;
  uint32_t entry, bit;     // request list entry and its doorbell bit
  uint8_t *utrd, *ucd, *data;
  uint64_t ucdPhys, dataPhys;
};
// The geometry of every slot, set once at bring-up (hostSlotGeometry), and the request list's form: in a cached region (each entry
// cleaned and invalidated by its own line) or on its own write-combined page (no cache maintenance).
static UfsSlot gSlotGeom[kSlots];
static bool gListUncached = false;
// Hardware IO-coherence fast path (migrated from caihong v110): stays false until NativeUfs
// passes a 3-round read-only LBA 1 silicon proof at bring-up (opt-out: native-ufs-coherent=0).
static bool gUfsCoherent = false;
// Set while that proof runs (hostProbeSnoop): only the data buffer goes without cache maintenance. The request list entry, the command
// and the response keep theirs, so the probe's own commands work on a controller that turns out not to snoop.
static bool gUfsProbing = false;
static int8_t gEntrySlot[32] = { -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
                                 -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1 };
// Doorbell bits of the commands rung and not yet seen complete (read by the completion interrupt), and per slot the completions the
// interrupt has seen (what a waiting command sleeps on).
static volatile uint32_t gOutstanding = 0;
static volatile uint32_t gSlotGen[kSlots] = {};

static void hostSlotGeometry (unsigned index, uint8_t *utrd, uint32_t entry, uint8_t *ucd, uint64_t ucdPhys, uint8_t *data,
                              uint64_t dataPhys)
{
  UfsSlot &slot = gSlotGeom[index];
  slot.index = index; slot.entry = entry; slot.bit = 1U << entry;
  slot.utrd = utrd; slot.ucd = ucd; slot.data = data; slot.ucdPhys = ucdPhys; slot.dataPhys = dataPhys;
  gEntrySlot[entry] = static_cast<int8_t> (index);
}

// Slots 0..count-1 of region A with the request list at its offset 0 (entry 2s).
static void hostSlotGeometryRegionA (unsigned count)
{
  for (unsigned e = 0; e < 32; ++e) gEntrySlot[e] = -1;
  gListUncached = false;
  for (unsigned s = 0; s < count && s < kRegionSlots; ++s)
    hostSlotGeometry (s, gHost.virt + ufsSlotUtrdOffset (s), ufsSlotEntry (s), gHost.virt + ufsSlotUcdOffset (s),
                      gHost.phys + ufsSlotUcdOffset (s), gHost.virt + ufsSlotDataOffset (s), gHost.phys + ufsSlotDataOffset (s));
}

static UfsSlot ufsSlot (unsigned index) { return gSlotGeom[index]; }

// Completion waits (hostWaitCompletion, supplied by the port): between two polls of a command, a port with the controller's interrupt
// sleeps until the interrupt sees this slot complete (or a short timeout) instead of spinning. `seen` is the slot's completion count
// read before the doorbell was polled, so a completion between that poll and the sleep is not missed.
struct HardwareTransferPort {
  const UfsSlot &slot;
  uint64_t deadline;
  uint32_t seen = 0;
  uint64_t started = mach_absolute_time ();   // when the wait began: the port polls first and sleeps only past its spin budget
  uint32_t doorbell () { seen = hostCompletionCount (slot.index); return (read32 (gHost.hc, 0x58) & slot.bit) ? 1U : 0U; }
  uint32_t interrupt () { return read32 (gHost.hc, 0x20); }
  uint32_t completedOcs () {
    if (gUfsCoherent) ufsCoherentAcquire ();
    else if (!gListUncached) cacheInvalidate (reinterpret_cast<const uint8_t *> (reinterpret_cast<uintptr_t> (slot.utrd) & ~uintptr_t (63)), 64);
    return *reinterpret_cast<volatile uint32_t *> (slot.utrd + 8) & 0xff;
  }
  bool expired () { return mach_absolute_time () >= deadline; }
  void delay () { hostWaitCompletion (slot.index, seen, started); }
};

static void putBe32 (uint8_t *at, uint32_t value)
{
  at[0] = static_cast<uint8_t> (value >> 24);
  at[1] = static_cast<uint8_t> (value >> 16);
  at[2] = static_cast<uint8_t> (value >> 8);
  at[3] = static_cast<uint8_t> (value);
}

static uint32_t loadBe32 (const uint8_t *at)
{
  return (uint32_t (at[0]) << 24) | (uint32_t (at[1]) << 16) | (uint32_t (at[2]) << 8) | at[3];
}

// Issue the UPIU already placed in the slot's command descriptor through its request list entry. `direction` is
// the UTRD data direction (0 none, 1 from host, 2 to host). Direction 1 is reachable only through hostWrite4k, which
// confines it to the persistent store window, and through SECURITY PROTOCOL OUT to the RPMB well-known LU (hostRpmbTransfer).
// Returns the overall command status (0 = completed) in *ocs. Timeout/fatal status quarantines the allocation, unless `quarantine`
// is false (the RPMB commands): then these failures only return their status. Commands of different slots run concurrently:
// each touches only its own entry, descriptor and data area, and rings only its own doorbell bit (writing 0 bits has no effect).
// hostSubmit's halves: hostIssue rings the doorbell (*deadline: when the command times out); hostAwait polls for its completion.
// One caller may have commands of several slots outstanding between them.
// Zero copy (Linux ufshcd and Apple's storage drivers DMA straight into the request's pages): a physical region description table
// built from the caller's buffer (hostBuildPrds) instead of the slot's data area. Up to kMaxPrds entries of up to 256 KiB each, at most
// kXferMax per command; the caller's buffer gets the cache maintenance the data area otherwise gets.
struct UfsPrd { uint64_t addr; uint32_t bytes; };
static constexpr unsigned kMaxPrds = (kUcdStride - kPrdtOffset) / 16;
static constexpr uint32_t kXferMax = 1U << 20, kPrdMax = 256U << 10;
static bool gZeroCopy = true;
// Data commands by path, for the log: straight to or from the caller's pages, or through the slot's data area with a copy.
static volatile uint64_t gDirectCommands = 0, gStagedCommands = 0;
// Commands in flight, for the log: when each slot's doorbell rang (0 while the slot has no command out) and the command's opcode (the
// SCSI opcode, or the UPIU transaction type for others). The log names the oldest, so a command that does not complete is visible.
static volatile uint64_t gSlotIssuedAt[kSlots] = {};
static volatile uint8_t gSlotOpcode[kSlots] = {};

static IOReturn hostIssue (const UfsSlot &slot, uint32_t direction, uint32_t dataBytes, uint32_t timeoutUs, uint64_t *deadline,
                           uint32_t *ocs, const UfsPrd *prd = nullptr, unsigned prds = 0, const void *buffer = nullptr,
                           bool quarantine = true)
{
  *ocs = 15;
  if (prds > kMaxPrds || (prds && !buffer)) return kIOReturnBadArgument;
  if (!timeoutUs || dataBytes > (prds ? kXferMax : kDataMax) || (dataBytes & 3) ||
      (dataBytes ? (direction != 1 && direction != 2) : direction != 0)) return kIOReturnBadArgument;
  if (gHost.poisoned) return kIOReturnNotReady;
  if (read32 (gHost.hc, 0x58) & slot.bit) {
    if (quarantine) {
      gHost.poisoned = true;
      gHost.ready = false;
    }
    return recordTransport (kIOReturnBusy, *ocs);
  }
  if (read32 (gHost.hc, 0x20) & kUfsFatalStatus) {
    if (quarantine) {
      gHost.poisoned = true;
      gHost.ready = false;
    }
    return recordTransport (kIOReturnIOError, *ocs);
  }
  gRootDiagnostic.command++;
  gRootDiagnostic.type = slot.ucd[0];
  gRootDiagnostic.lun = slot.ucd[2];
  gRootDiagnostic.opcode = slot.ucd[gRootDiagnostic.type == 1 ? 16 : 12];
  gRootDiagnostic.scsi = 0xffff;
  gRootDiagnostic.response = 0;
  gRootDiagnostic.protocol = 0;
  gRootDiagnostic.residual = 0;
  gRootDiagnostic.sense = 0;
  uint8_t *utrd = slot.utrd;
  uint64_t ucdPhys = slot.ucdPhys;
  uint32_t *words = reinterpret_cast<uint32_t *> (utrd);
  for (unsigned index = 0; index < 8; index++) {
    words[index] = 0;
  }
  // I (bit 24): the completion sets IS.UTRCS and raises the interrupt (UFSHCI UTRD dword 0; Linux ufshcd UTP_REQ_DESC_INT_CMD).
  words[0] = 0x10000000U | (direction << 25) | (hostInterruptMode () ? 1U << 24 : 0U);
  words[2] = 0x0fU;
  words[4] = static_cast<uint32_t> (ucdPhys);
  words[5] = static_cast<uint32_t> (ucdPhys >> 32);
  words[6] = (512U >> 2) | ((kRspOffset >> 2) << 16);
  const unsigned entries = dataBytes ? (prds ? prds : 1U) : 0U;
  words[7] = entries | ((kPrdtOffset >> 2) << 16);
  if (dataBytes) {
    uint32_t *table = reinterpret_cast<uint32_t *> (slot.ucd + kPrdtOffset);
    uint64_t sum = 0;
    for (unsigned i = 0; i < entries; ++i) {
      const uint64_t address = prds ? prd[i].addr : slot.dataPhys;
      const uint32_t bytes = prds ? prd[i].bytes : dataBytes;
      if (!bytes || bytes > kPrdMax || (bytes & 3) || (address & 3)) return kIOReturnBadArgument;
      table[4 * i] = static_cast<uint32_t> (address);
      table[4 * i + 1] = static_cast<uint32_t> (address >> 32);
      table[4 * i + 2] = 0;
      table[4 * i + 3] = bytes - 1;
      sum += bytes;
    }
    if (sum != dataBytes) return kIOReturnBadArgument;
  }
  if (!gListUncached && !gUfsCoherent) cacheCivac (slot.utrd, 32);
  cacheCivac (slot.ucd, kPrdtOffset + 16 * (entries ? entries : 1U));
  if (gUfsCoherent || gUfsProbing) {
    ufsCoherentRelease ();
  } else if (dataBytes) {
    const void *target = prds ? buffer : slot.data;
    if (direction == 1) cacheClean (target, dataBytes);
    else cacheCivac (target, dataBytes);
  }
  if (!hostInterruptMode ()) hostWrite (0x20, 1);  // Acknowledge completion only; preserve error evidence. With interrupts the handler does.
  clock_interval_to_deadline (timeoutUs, kMicrosecondScale, deadline);
  __atomic_or_fetch (&gOutstanding, slot.bit, __ATOMIC_RELEASE);
  gSlotOpcode[slot.index] = slot.ucd[slot.ucd[0] == 1 ? 16 : 12];
  __atomic_store_n (&gSlotIssuedAt[slot.index], mach_absolute_time (), __ATOMIC_RELAXED);
  hostWrite (0x58, slot.bit);
  return kIOReturnSuccess;
}

// `direction` is the command's UTRD data direction. Only data the device wrote (2) is invalidated after the command: the device does
// not change the data of a write (1), which was cleaned to memory before the doorbell, so its cache lines need nothing (Linux's
// arch_sync_dma_for_cpu returns at once for DMA_TO_DEVICE). An invalidate there would also drop a line a CPU wrote to the caller's
// page while the command ran.
// With `quarantine` false (the RPMB commands) a command that does not complete only returns its status; it stays in gOutstanding,
// which tells the caller that the controller may still own the slot.
static IOReturn hostAwait (const UfsSlot &slot, uint32_t dataBytes, uint64_t deadline, uint32_t *ocs, const void *buffer = nullptr,
                           unsigned direction = 2, bool quarantine = true)
{
  HardwareTransferPort port = { slot, deadline, 0 };
  UfsTransferPoll state;
  UfsTransferEnd end = pollUfsTransfer (port, state);
  __atomic_store_n (&gSlotIssuedAt[slot.index], 0, __ATOMIC_RELAXED);
  if (end == UfsTransferEnd::Completed) {
    __atomic_and_fetch (&gOutstanding, ~slot.bit, __ATOMIC_RELEASE);
    hostWaitDone (port.started);
  }
  gRootDiagnostic.polls = state.polls;
  gRootDiagnostic.dbSeen = state.doorbellSeen;
  gRootDiagnostic.isSeen = state.interruptSeen;
  *ocs = state.ocs;
  if (end != UfsTransferEnd::Completed) {
    // No cancel/reset/retry: the controller may still own the buffer, even
    // with DB=0. Keep it allocated and prohibit all subsequent CPU writes.
    if (quarantine) {
      gHost.poisoned = true;
      gHost.ready = false;
    }
    return recordTransport (end == UfsTransferEnd::Timeout ? kIOReturnTimeout : kIOReturnIOError, *ocs);
  }
  if (gUfsCoherent) {
    ufsCoherentAcquire ();
  } else {
    cacheInvalidate (slot.ucd, kPrdtOffset);
    if (gUfsProbing) {
      ufsCoherentAcquire ();
    } else if (dataBytes && direction != 1) {
      cacheInvalidate (buffer ? buffer : slot.data, dataBytes);
    }
  }
  gRootDiagnostic.response = loadBe32 (slot.ucd + kRspOffset);
  return recordTransport (*ocs == 0 ? kIOReturnSuccess : kIOReturnIOError, *ocs);
}

static IOReturn hostSubmit (const UfsSlot &slot, uint32_t direction, uint32_t dataBytes, uint32_t timeoutUs, uint32_t *ocs)
{
  uint64_t deadline = 0;
  IOReturn result = hostIssue (slot, direction, dataBytes, timeoutUs, &deadline, ocs);
  return result != kIOReturnSuccess ? result : hostAwait (slot, dataBytes, deadline, ocs, nullptr, direction);
}

// `quarantine` as in hostIssue.
static bool hostClearUcd (const UfsSlot &slot, bool quarantine = true)
{
  if (gHost.poisoned) return false;
  // Check before touching the command/response area, not just before ringing.
  if (read32 (gHost.hc, 0x58) & slot.bit) {
    if (quarantine) {
      gHost.poisoned = true;
      gHost.ready = false;
    }
    recordTransport (kIOReturnBusy, 15);
    return false;
  }
  if (read32 (gHost.hc, 0x20) & kUfsFatalStatus) {
    if (quarantine) {
      gHost.poisoned = true;
      gHost.ready = false;
    }
    recordTransport (kIOReturnIOError, 15);
    return false;
  }
  uint32_t *words = reinterpret_cast<uint32_t *> (slot.ucd);
  for (unsigned index = 0; index < (kPrdtOffset + 16) / 4; index++) {
    words[index] = 0;
  }
  return true;
}

static IOReturn hostProtocolError (uint32_t reason)
{
  gRootDiagnostic.protocol = reason;
  gHost.ready = false;
  gHost.poisoned = true;
  return recordTransport (kIOReturnIOError, gRootDiagnostic.ocs);
}

// Validate a completed response before interpreting zero-filled status bytes.
// Protocol codes: 1 type, 2 task tag, 3 LUN, 4 length/EHS, 5 query echo,
// 6 short/overrun transfer, 7 nonzero NOP result.
static IOReturn hostResponseHeader (const UfsSlot &slot, uint8_t type, uint8_t lun, uint8_t tag)
{
  const uint8_t *rsp = slot.ucd + kRspOffset;
  if (rsp[0] != type) return hostProtocolError (1);
  if (rsp[3] != tag) return hostProtocolError (2);
  if (rsp[2] != lun) return hostProtocolError (3);
  unsigned length = (unsigned (rsp[10]) << 8) | rsp[11];
  if (rsp[8] || length > 512 - 32) return hostProtocolError (4);
  return kIOReturnSuccess;
}

// Bring-up commands (NOP, query, the wake-up SCSI commands) run on slot 0 before any other command can start.
static IOReturn hostNop (void)
{
  const UfsSlot slot = ufsSlot (0);
  if (!hostClearUcd (slot)) return kIOReturnNotReady;
  slot.ucd[3] = 1;
  uint32_t ocs = 15;
  IOReturn result = hostSubmit (slot, 0, 0, 200000, &ocs);
  if (result != kIOReturnSuccess) return result;
  result = hostResponseHeader (slot, 0x20, 0, 1);
  if (result != kIOReturnSuccess) return result;
  const uint8_t *rsp = slot.ucd + kRspOffset;
  if (rsp[10] || rsp[11]) return hostProtocolError (4);
  if (rsp[6] || rsp[7]) return hostProtocolError (7);
  return kIOReturnSuccess;
}

// Run a SCSI command. direction 0: no data, 1: host -> device from the DMA data area (already filled by the caller), 2: device
// -> host into the DMA data area. Only hostWrite4k and the RPMB SECURITY PROTOCOL OUT pass direction 1.
// The task tag is the slot's request list entry, unique among the commands in flight. hostScsiIssue builds and rings the command,
// hostScsiAwait waits for it and checks its response; hostScsiDir runs both. `quarantine` as in hostIssue.
static IOReturn hostScsiIssue (const UfsSlot &slot, uint8_t lun, const uint8_t *cdb, unsigned cdbLength, unsigned direction,
                               uint32_t dataBytes, uint32_t timeoutUs, uint64_t *deadline, uint32_t *scsiStatus,
                               const UfsPrd *prd = nullptr, unsigned prds = 0, const void *buffer = nullptr,
                               bool quarantine = true)
{
  *scsiStatus = 0xffff;
  if (!cdb || !cdbLength || cdbLength > 16 || dataBytes > (prds ? kXferMax : kDataMax) || direction > 2 ||
      (dataBytes & 3) || (dataBytes ? !direction : direction)) return kIOReturnBadArgument;
  if (!hostClearUcd (slot, quarantine)) return kIOReturnNotReady;
  uint8_t *ucd = slot.ucd;
  const uint8_t tag = static_cast<uint8_t> (slot.entry);
  ucd[0] = 0x01;                      // COMMAND UPIU
  ucd[1] = direction == 2 ? 0x40 : direction == 1 ? 0x20 : 0x00;   // R: data in, W: data out
  ucd[2] = lun;
  ucd[3] = tag;
  putBe32 (ucd + 12, dataBytes);
  for (unsigned index = 0; index < cdbLength; index++) {
    ucd[16 + index] = cdb[index];
  }
  uint32_t ocs = 0xf;
  return hostIssue (slot, direction ? direction : 0U, dataBytes, timeoutUs, deadline, &ocs, prd, prds, buffer, quarantine);
}

static IOReturn hostScsiAwait (const UfsSlot &slot, uint8_t lun, uint32_t dataBytes, uint64_t deadline, uint32_t *scsiStatus,
                               const void *buffer = nullptr, unsigned direction = 2)
{
  *scsiStatus = 0xffff;
  uint32_t ocs = 0xf;
  IOReturn status = hostAwait (slot, dataBytes, deadline, &ocs, buffer, direction);
  if (status != kIOReturnSuccess) return status;
  const uint8_t tag = static_cast<uint8_t> (slot.entry);
  status = hostResponseHeader (slot, 0x21, lun, tag);
  if (status != kIOReturnSuccess) return status;
  const uint8_t *rsp = slot.ucd + kRspOffset;
  *scsiStatus = (uint32_t (rsp[6]) << 8) | rsp[7];
  gRootDiagnostic.scsi = *scsiStatus;
  gRootDiagnostic.residual = loadBe32 (rsp + 12);
  unsigned length = (unsigned (rsp[10]) << 8) | rsp[11];
  if (length) {
    unsigned senseLength = (unsigned (rsp[32]) << 8) | rsp[33];
    if (length < 2 || senseLength > length - 2) return hostProtocolError (4);
    const uint8_t *sense = rsp + 34;
    if (senseLength >= 14 && ((sense[0] & 0x7f) == 0x70 || (sense[0] & 0x7f) == 0x71))
      gRootDiagnostic.sense = (uint32_t (sense[2] & 15) << 16) | (uint32_t (sense[12]) << 8) | sense[13];
    else if (senseLength >= 4 && ((sense[0] & 0x7f) == 0x72 || (sense[0] & 0x7f) == 0x73))
      gRootDiagnostic.sense = (uint32_t (sense[1] & 15) << 16) | (uint32_t (sense[2]) << 8) | sense[3];
  }
  if (!*scsiStatus && ((rsp[1] & 0x60) || gRootDiagnostic.residual)) return hostProtocolError (6);
  IOReturn result = *scsiStatus == 0 ? kIOReturnSuccess : kIOReturnNotReady;
  gRootDiagnostic.result = static_cast<uint32_t> (result);
  return result;
}

static IOReturn hostScsiDir (const UfsSlot &slot, uint8_t lun, const uint8_t *cdb, unsigned cdbLength, unsigned direction,
                             uint32_t dataBytes, uint32_t timeoutUs, uint32_t *scsiStatus,
                             const UfsPrd *prd = nullptr, unsigned prds = 0, const void *buffer = nullptr)
{
  uint64_t deadline = 0;
  IOReturn status = hostScsiIssue (slot, lun, cdb, cdbLength, direction, dataBytes, timeoutUs, &deadline, scsiStatus, prd, prds, buffer);
  return status != kIOReturnSuccess ? status
                                    : hostScsiAwait (slot, lun, dataBytes, deadline, scsiStatus, prds ? buffer : nullptr, direction);
}

// The original read-only entry point: data, when present, always flows device -> host.
static IOReturn hostScsi (uint8_t lun, const uint8_t *cdb, unsigned cdbLength, bool toHost, uint32_t dataBytes,
                          uint32_t timeoutUs, uint32_t *scsiStatus)
{
  if (dataBytes && !toHost) { *scsiStatus = 0xffff; return kIOReturnBadArgument; }
  return hostScsiDir (ufsSlot (0), lun, cdb, cdbLength, dataBytes ? 2U : 0U, dataBytes, timeoutUs, scsiStatus);
}

// Query read request (opcode 0x03 READ ATTRIBUTE / 0x05 READ FLAG). Returns the value field.
static IOReturn hostQueryRead (uint8_t opcode, uint8_t idn, uint32_t *value)
{
  if (!value || (opcode != 3 && opcode != 5)) return kIOReturnBadArgument;
  const UfsSlot slot = ufsSlot (0);
  if (!hostClearUcd (slot)) return kIOReturnNotReady;
  uint8_t *ucd = slot.ucd;
  ucd[0] = 0x16;                      // QUERY REQUEST
  ucd[3] = 1;
  ucd[5] = 0x01;                      // standard read request (header dword 1, byte 1)
  ucd[12] = opcode;
  ucd[13] = idn;
  uint32_t ocs = 0xf;
  IOReturn status = hostSubmit (slot, 0, 0, 200000, &ocs);
  if (status != kIOReturnSuccess) {
    return status;
  }
  status = hostResponseHeader (slot, 0x36, 0, 1);
  if (status != kIOReturnSuccess) return status;
  const uint8_t *rsp = ucd + kRspOffset;
  if (rsp[10] || rsp[11]) return hostProtocolError (4);
  if (rsp[12] != opcode || rsp[13] != idn || rsp[14] || rsp[15]) return hostProtocolError (5);
  if (rsp[6] != 0) {
    gRootDiagnostic.result = static_cast<uint32_t> (kIOReturnError);
    return kIOReturnError;
  }
  *value = loadBe32 (rsp + 20);
  return kIOReturnSuccess;
}

// ---- Command slots ------------------------------------------------------------------------------------------------
// gSlotCount slots exist (hostSlotsInit: what the DMA region and the request list hold). With more than one, the last is kept for
// the panic path, which must not wait, and the others form the pool that block I/O takes a slot from for one command.
static unsigned gSlotCount = 1;
static uint32_t gSlotFree = 1;
static IOLock *gSlotLock = nullptr;
// Pool statistics (under gSlotLock): slots taken now, the most taken at once, takes that had to wait for a slot.
static volatile uint32_t gSlotsBusy = 0;
static uint32_t gSlotsPeak = 0;
static uint64_t gSlotWaits = 0;
static volatile uint32_t gSlotWaitersNow = 0;   // takers waiting for a slot now, for the log
// With the pool empty, takers queue in arrival order and a freed slot goes straight to the oldest of them (no thread can be passed over).
struct UfsSlotWaiter { UfsSlotWaiter *next; int slot; };
static UfsSlotWaiter *gSlotWaitHead = nullptr, *gSlotWaitTail = nullptr;
// Hybrid completion waits (as Linux's hybrid block polling): a wait polls for its first gSpinUs microseconds, then sleeps on the
// completion interrupt. Short commands complete while polling; long ones leave the CPU after the budget.
static uint32_t gSpinUs = 200;
// Set once by the panic path (native_ufs_log_panic). The CPUs that still run may hold a slot forever, so with one slot it is tried for
// 200 ms and then used anyway. Commands only poll (TransferPoll.h), so they also run with interrupts masked.
static bool gHostPanic = false;

static void hostSlotsInit (unsigned count, IOLock *lock)
{
  gSlotCount = count < 1 ? 1 : count > kSlots ? kSlots : count;
  gSlotFree = gSlotCount > 1 ? (1U << (gSlotCount - 1)) - 1 : 1;
  gSlotLock = lock;
}

// Returns the slot to use; *pooled says whether it must be given back.
static UfsSlot hostSlotTake (bool *pooled)
{
  *pooled = false;
  if (gHostPanic) {
    if (gSlotCount > 1) return ufsSlot (gSlotCount - 1);
    for (unsigned tries = 0; tries < 200000; tries++) {
      if (IOLockTryLock (gSlotLock)) {
        const bool free = gSlotFree & 1;
        if (free) gSlotFree = 0;
        IOLockUnlock (gSlotLock);
        if (free) { *pooled = true; break; }
      }
      IODelay (1);
    }
    return ufsSlot (0);
  }
  IOLockLock (gSlotLock);
  unsigned index;
  if (gSlotFree) {
    index = static_cast<unsigned> (__builtin_ctz (gSlotFree));
    gSlotFree &= ~(1U << index);
  } else {
    ++gSlotWaits;
    UfsSlotWaiter waiter = { nullptr, -1 };
    if (gSlotWaitTail) gSlotWaitTail->next = &waiter; else gSlotWaitHead = &waiter;
    gSlotWaitTail = &waiter;
    __atomic_fetch_add (&gSlotWaitersNow, 1, __ATOMIC_RELAXED);
    while (waiter.slot < 0) IOLockSleep (gSlotLock, &waiter, THREAD_UNINT);
    __atomic_fetch_sub (&gSlotWaitersNow, 1, __ATOMIC_RELAXED);
    index = static_cast<unsigned> (waiter.slot);
  }
  const uint32_t busyNow = __atomic_add_fetch (&gSlotsBusy, 1, __ATOMIC_RELAXED);
  if (busyNow > gSlotsPeak) gSlotsPeak = busyNow;
  IOLockUnlock (gSlotLock);
  *pooled = true;
  return ufsSlot (index);
}

static void hostSlotGive (const UfsSlot &slot, bool pooled)
{
  if (!pooled) return;
  if (gHostPanic) { gSlotFree |= 1U << slot.index; return; }   // no sleeper wakes in a panic
  IOLockLock (gSlotLock);
  __atomic_sub_fetch (&gSlotsBusy, 1, __ATOMIC_RELAXED);
  if (UfsSlotWaiter *waiter = gSlotWaitHead) {
    gSlotWaitHead = waiter->next;
    if (!gSlotWaitHead) gSlotWaitTail = nullptr;
    waiter->slot = static_cast<int> (slot.index);
    IOLockWakeup (gSlotLock, waiter, true);
  } else {
    gSlotFree |= 1U << slot.index;
  }
  IOLockUnlock (gSlotLock);
}

// A command the device refused for now: BUSY (0x08) or TASK SET FULL (0x28), as when more commands are queued than it accepts. It is
// sent again after a short pause, up to kBusyRetries times; any other status is final.
static constexpr unsigned kBusyRetries = 50;
static volatile uint64_t gBusyRetries = 0;   // commands sent again, for the log
static bool hostRetryable (IOReturn status, uint32_t scsi, unsigned attempt)
{
  if (status != kIOReturnNotReady || (scsi != 0x08 && scsi != 0x28) || attempt >= kBusyRetries) return false;
  __atomic_fetch_add (&gBusyRetries, 1, __ATOMIC_RELAXED);
  IODelay (attempt < 4 ? 50U << attempt : 1000U);
  return true;
}

// The PRDT of a buffer for zero copy: its pages' DMA addresses (hostDmaAddress, supplied by the port; 0 = not reachable), adjacent
// pages merged. 0 when the buffer does not qualify (not page aligned, a partial page, longer than kXferMax, an unreachable page, more
// than kMaxPrds entries): the caller then uses the slot's data area.
static unsigned hostBuildPrds (const void *buffer, uint64_t bytes, UfsPrd *prd)
{
  if (!gZeroCopy || (reinterpret_cast<uintptr_t> (buffer) & 4095) || !bytes || (bytes & 4095) || bytes > kXferMax) return 0;
  unsigned count = 0;
  for (uint64_t at = 0; at < bytes; at += 4096) {
    const uint64_t address = hostDmaAddress (static_cast<const uint8_t *> (buffer) + at);
    if (!address || (address & 4095)) return 0;
    if (count && prd[count - 1].addr + prd[count - 1].bytes == address && prd[count - 1].bytes + 4096 <= kPrdMax) {
      prd[count - 1].bytes += 4096;
    } else {
      if (count == kMaxPrds) return 0;
      prd[count].addr = address; prd[count].bytes = 4096; ++count;
    }
  }
  return count;
}

// Read `blocks` 4096-byte blocks of LUN `lun` starting at `lba` into dst: one command of up to kXferMax straight into dst when it
// qualifies for zero copy, else commands of up to kDataMax through the slot's data area.
static IOReturn hostRead4k (uint8_t lun, uint64_t lba, uint32_t blocks, void *dst)
{
  if (!gHost.ready || !dst || !blocks || lba > 0xffffffffULL - (blocks - 1)) {
    return kIOReturnBadArgument;
  }
  UfsPrd prd[kMaxPrds];
  const unsigned prds = blocks <= kXferMax / 4096 ? hostBuildPrds (dst, uint64_t (blocks) * 4096, prd) : 0;
  if (!prds && blocks > kDataMax / 4096) {
    // Beyond one command: pieces of kXferMax (each tried for zero copy again), or of kDataMax through the data area.
    const uint32_t step = blocks > kXferMax / 4096 ? kXferMax / 4096 : kDataMax / 4096;
    for (uint32_t done = 0; done < blocks; done += step) {
      const uint32_t chunk = blocks - done > step ? step : blocks - done;
      IOReturn status = hostRead4k (lun, lba + done, chunk, static_cast<uint8_t *> (dst) + uint64_t (done) * 4096);
      if (status != kIOReturnSuccess) return status;
    }
    return kIOReturnSuccess;
  }
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  gRootDiagnostic.lba = lba;
  __atomic_fetch_add (prds ? &gDirectCommands : &gStagedCommands, 1, __ATOMIC_RELAXED);
  uint8_t cdb[10] = { 0x28, 0, uint8_t (lba >> 24), uint8_t (lba >> 16), uint8_t (lba >> 8), uint8_t (lba),
                      0, uint8_t (blocks >> 8), uint8_t (blocks), 0 };
  uint32_t scsi = 0;
  IOReturn status;
  for (unsigned attempt = 0;; ++attempt) {
    status = hostScsiDir (slot, lun, cdb, 10, 2, blocks * 4096U, 10000000, &scsi, prds ? prd : nullptr, prds, prds ? dst : nullptr);
    if (!hostRetryable (status, scsi, attempt)) break;
  }
  if (status == kIOReturnSuccess && !prds) {
    memcpy (dst, slot.data, blocks * 4096U);
  }
  hostSlotGive (slot, pooled);
  return status;
}

// A pooled slot only when one is free now: never waits, never in a panic. A caller that already holds slots must not queue behind takers
// that may be waiting for those very slots.
static bool hostSlotTryTake (UfsSlot *slot, bool *pooled)
{
  *pooled = false;
  if (gHostPanic || gSlotCount < 2) return false;
  IOLockLock (gSlotLock);
  if (!gSlotFree) { IOLockUnlock (gSlotLock); return false; }
  const unsigned index = static_cast<unsigned> (__builtin_ctz (gSlotFree));
  gSlotFree &= ~(1U << index);
  const uint32_t busyNow = __atomic_add_fetch (&gSlotsBusy, 1, __ATOMIC_RELAXED);
  if (busyNow > gSlotsPeak) gSlotsPeak = busyNow;
  IOLockUnlock (gSlotLock);
  *pooled = true;
  *slot = ufsSlot (index);
  return true;
}

// Several READ(10)s of one caller in flight together (caihong's pipelined DirectUfsData path): up to kReadPipe runs are issued, each on its
// own slot, before the first is awaited. The first run waits for a slot as hostRead4k does; the others take only slots free now. A run
// that cannot go this way (larger than one command, no slot free, its issue or completion failed) is read on its own by hostRead4k, with
// that path's retries. Every run is checked before anything is issued.
struct UfsReadRun { uint64_t lba; uint32_t blocks; void *dst; };
static constexpr unsigned kReadPipe = 4;
static IOReturn hostReadRuns (uint8_t lun, const UfsReadRun *runs, unsigned count)
{
  if (!gHost.ready || (count && !runs)) return kIOReturnBadArgument;
  for (unsigned i = 0; i < count; ++i) {
    if (!runs[i].dst || !runs[i].blocks || runs[i].lba > 0xffffffffULL - (runs[i].blocks - 1)) return kIOReturnBadArgument;
  }
  IOReturn result = kIOReturnSuccess;
  UfsPrd prd[kMaxPrds];
  for (unsigned base = 0; base < count; base += kReadPipe) {
    const unsigned n = count - base < kReadPipe ? count - base : kReadPipe;
    UfsSlot slot[kReadPipe];
    bool pooled[kReadPipe] = {}, inFlight[kReadPipe] = {}, zeroCopy[kReadPipe] = {};
    uint64_t deadline[kReadPipe] = {};
    uint32_t scsi[kReadPipe] = {};
    for (unsigned i = 0; i < n; ++i) {
      const UfsReadRun &r = runs[base + i];
      if (r.blocks > kXferMax / 4096) continue;
      const unsigned prds = hostBuildPrds (r.dst, uint64_t (r.blocks) * 4096, prd);
      if (!prds && r.blocks > kDataMax / 4096) continue;
      if (i == 0) slot[i] = hostSlotTake (&pooled[i]);
      else if (!hostSlotTryTake (&slot[i], &pooled[i])) continue;
      gRootDiagnostic.lba = r.lba;
      __atomic_fetch_add (prds ? &gDirectCommands : &gStagedCommands, 1, __ATOMIC_RELAXED);
      const uint8_t cdb[10] = { 0x28, 0, uint8_t (r.lba >> 24), uint8_t (r.lba >> 16), uint8_t (r.lba >> 8), uint8_t (r.lba),
                                0, uint8_t (r.blocks >> 8), uint8_t (r.blocks), 0 };
      if (hostScsiIssue (slot[i], lun, cdb, 10, 2, r.blocks * 4096U, 10000000, &deadline[i], &scsi[i], prds ? prd : nullptr, prds,
                         prds ? r.dst : nullptr) == kIOReturnSuccess) {
        inFlight[i] = true;
        zeroCopy[i] = prds != 0;
      } else {
        hostSlotGive (slot[i], pooled[i]);
      }
    }
    for (unsigned i = 0; i < n; ++i) {
      if (!inFlight[i]) continue;
      const UfsReadRun &r = runs[base + i];
      const IOReturn status = hostScsiAwait (slot[i], lun, r.blocks * 4096U, deadline[i], &scsi[i], zeroCopy[i] ? r.dst : nullptr, 2);
      if (status == kIOReturnSuccess && !zeroCopy[i]) memcpy (r.dst, slot[i].data, r.blocks * 4096U);
      hostSlotGive (slot[i], pooled[i]);
      if (status != kIOReturnSuccess) inFlight[i] = false;
    }
    for (unsigned i = 0; i < n; ++i) {
      if (inFlight[i]) continue;
      const UfsReadRun &r = runs[base + i];
      const IOReturn status = hostRead4k (lun, r.lba, r.blocks, r.dst);
      if (status != kIOReturnSuccess && result == kIOReturnSuccess) result = status;
    }
  }
  return result;
}

// ---- Persistent store and log windows ------------------------------------------------------------------------------
// The only place this driver writes. At most two windows of 4096-byte LBAs on LUN 0 (the Data store and the diagnostic log),
// each opened once by its integration after it has proved that the window lies inside the userdata partition and clear of the
// root image; every write is checked against them again here, so nothing outside them can be written even if a caller is wrong.
static bool gStoreOpen = false, gLogOpen = false;
static uint64_t gStoreFirst = 0, gStoreBlocks = 0, gLogFirst = 0, gLogBlocks = 0;

static bool hostLogOpen (uint64_t first, uint64_t blocks)
{
  if (gLogOpen || !blocks || first > 0xffffffffULL || blocks > 0xffffffffULL - first) return false;
  if (gStoreOpen && first < gStoreFirst + gStoreBlocks && gStoreFirst < first + blocks) return false;
  gLogFirst = first;
  gLogBlocks = blocks;
  gLogOpen = true;
  return true;
}

static bool hostInWindow (uint64_t lba, uint32_t blocks)
{
  if (gStoreOpen && lba >= gStoreFirst && lba - gStoreFirst < gStoreBlocks && blocks <= gStoreBlocks - (lba - gStoreFirst)) return true;
  return gLogOpen && lba >= gLogFirst && lba - gLogFirst < gLogBlocks && blocks <= gLogBlocks - (lba - gLogFirst);
}

static bool hostStoreOpen (uint64_t first, uint64_t blocks)
{
  if (gStoreOpen || !blocks || first > 0xffffffffULL || blocks > 0xffffffffULL - first) return false;
  if (gLogOpen && first < gLogFirst + gLogBlocks && gLogFirst < first + blocks) return false;
  gStoreFirst = first;
  gStoreBlocks = blocks;
  gStoreOpen = true;
  return true;
}

// WRITE(10) of `blocks` 4096-byte blocks from src to lba on LUN 0; the range must lie inside one open window.
static IOReturn hostWrite4k (uint8_t lun, uint64_t lba, uint32_t blocks, const void *src, bool fua = false)
{
  if (!gHost.ready || !src || !blocks || blocks > kXferMax / 4096 || lun != 0 || !hostInWindow (lba, blocks)) {
    return kIOReturnBadArgument;
  }
  UfsPrd prd[kMaxPrds];
  const unsigned prds = hostBuildPrds (src, uint64_t (blocks) * 4096, prd);
  if (!prds && blocks > kDataMax / 4096) {
    for (uint32_t done = 0; done < blocks; done += kDataMax / 4096) {
      const uint32_t chunk = blocks - done > kDataMax / 4096 ? kDataMax / 4096 : blocks - done;
      IOReturn status = hostWrite4k (lun, lba + done, chunk, static_cast<const uint8_t *> (src) + uint64_t (done) * 4096, fua);
      if (status != kIOReturnSuccess) return status;
    }
    return kIOReturnSuccess;
  }
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  gRootDiagnostic.lba = lba;
  __atomic_fetch_add (prds ? &gDirectCommands : &gStagedCommands, 1, __ATOMIC_RELAXED);
  if (!prds) memcpy (slot.data, src, blocks * 4096U);
  uint8_t cdb[10] = { 0x2a, uint8_t (fua ? 0x08 : 0), uint8_t (lba >> 24), uint8_t (lba >> 16), uint8_t (lba >> 8), uint8_t (lba),
                      0, uint8_t (blocks >> 8), uint8_t (blocks), 0 };
  uint32_t scsi = 0;
  IOReturn status;
  for (unsigned attempt = 0;; ++attempt) {
    status = hostScsiDir (slot, 0, cdb, 10, 1, blocks * 4096U, 15000000, &scsi, prds ? prd : nullptr, prds, prds ? src : nullptr);
    if (!hostRetryable (status, scsi, attempt)) break;
  }
  hostSlotGive (slot, pooled);
  return status;
}

// SYNCHRONIZE CACHE(10) for the whole LUN: every write that completed before this call is on the medium when it returns.
static IOReturn hostSyncCache (void)
{
  if (!gHost.ready || (!gStoreOpen && !gLogOpen)) return kIOReturnNotReady;
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  uint8_t cdb[10] = { 0x35 };
  uint32_t scsi = 0;
  IOReturn status;
  for (unsigned attempt = 0;; ++attempt) {
    status = hostScsiDir (slot, 0, cdb, 10, 0, 0, 10000000, &scsi);
    if (!hostRetryable (status, scsi, attempt)) break;
  }
  hostSlotGive (slot, pooled);
  return status;
}

// Runtime UFS Read Descriptor (opcode 0x01) on a pooled slot: safe alongside active block I/O.
static IOReturn hostQueryReadDesc (uint8_t idn, uint8_t index, void *dst, uint32_t maxBytes, uint32_t *actualBytes)
{
  if (!gHost.ready || !dst || !maxBytes || maxBytes > 512 - 32) return kIOReturnBadArgument;
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  if (!hostClearUcd (slot)) { hostSlotGive (slot, pooled); return kIOReturnNotReady; }
  uint8_t *ucd = slot.ucd;
  const uint8_t tag = static_cast<uint8_t> (slot.entry);
  ucd[0] = 0x16;                      // QUERY REQUEST
  ucd[3] = tag;
  ucd[5] = 0x01;                      // standard read request
  ucd[12] = 0x01;                     // READ DESCRIPTOR
  ucd[13] = idn;
  ucd[14] = index;
  ucd[18] = static_cast<uint8_t> (maxBytes >> 8);
  ucd[19] = static_cast<uint8_t> (maxBytes);
  uint32_t ocs = 0xf;
  IOReturn status = hostSubmit (slot, 0, 0, 500000, &ocs);
  if (status == kIOReturnSuccess) status = hostResponseHeader (slot, 0x36, 0, tag);
  if (status == kIOReturnSuccess) {
    const uint8_t *rsp = ucd + kRspOffset;
    if (rsp[12] != 0x01 || rsp[13] != idn || rsp[14] != index || rsp[15]) status = hostProtocolError (5);
    else if (rsp[6] != 0) status = kIOReturnError;
    else {
      uint32_t len = (uint32_t (rsp[10]) << 8) | rsp[11];
      if (len > maxBytes) len = maxBytes;
      if (len) memcpy (dst, rsp + 32, len);
      if (actualBytes) *actualBytes = len;
    }
  }
  hostSlotGive (slot, pooled);
  return status;
}

// Runtime SCSI command strictly on W-LUN 0xC4 (RPMB): TEST UNIT READY (0x00), SECURITY PROTOCOL IN (0xA2), SECURITY PROTOCOL OUT (0xB5).
static IOReturn hostRpmbScsi (const uint8_t *cdb, uint32_t cdbLen, unsigned direction, void *buf, uint32_t bytes, uint32_t *scsiStatus)
{
  if (!gHost.ready || !cdb || !cdbLen || cdbLen > 16 || direction > 2 || bytes > kDataMax || (bytes & 3) ||
      (bytes ? (!direction || !buf) : direction)) return kIOReturnBadArgument;
  if (cdb[0] != 0x00 && cdb[0] != 0xa2 && cdb[0] != 0xb5) return kIOReturnUnsupported;
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  if (direction == 1 && bytes) memcpy (slot.data, buf, bytes);
  uint32_t scsi = 0;
  IOReturn status;
  for (unsigned attempt = 0;; ++attempt) {
    status = hostScsiDir (slot, 0xc4, cdb, cdbLen, direction, bytes, 2000000, &scsi);
    if (!hostRetryable (status, scsi, attempt)) break;
  }
  if (scsiStatus) *scsiStatus = scsi;
  if (status == kIOReturnSuccess && direction == 2 && bytes) memcpy (buf, slot.data, bytes);
  hostSlotGive (slot, pooled);
  return status;
}

// ---- RPMB well-known LU ---------------------------------------------------------------------------------------------
// The devauth listener relays RPMB frames between the secure world and LU 0xC4, as librpmbservice's rpmb_ufs.c does through Linux's
// UFS BSG nodes. An RPMB failure may fail only authentication, never block I/O, so these commands and descriptor queries have their
// own response checks: a bad response, a short transfer, a bad sense length, a SCSI status or a timeout only returns an error.
// Nothing here quarantines the host, and no REQUEST SENSE is sent. The one exception is outside this path: a fatal controller status
// (kUfsFatalStatus in IS) raised during an RPMB command stays in IS, and the next root command sees it and quarantines the host, since
// there is no host reset path. BUSY and TASK SET FULL are sent again as for block I/O (hostRetryable). A quarantined, not ready or
// panicking host is refused before any register or DMA access.
// One call runs at a time (gRpmbState 1): a concurrent call returns kIOReturnBusy. Each runs on a pooled slot. A command not seen
// complete may leave its slot with the controller: that slot stays out of the pool for good and RPMB stays off (gRpmbState 2), so the
// pool loses at most one slot. RPMB therefore needs at least two pooled slots (gSlotCount >= 3: the last slot is the panic path's).
static constexpr uint8_t kRpmbLun = 0xc4;
static constexpr uint32_t kRpmbTimeoutUs = 2000000;
static constexpr uint8_t kRpmbDescriptorMax = 255;   // READ DESCRIPTOR length asked for (Linux's QUERY_DESC_MAX_SIZE)
static volatile uint32_t gRpmbState = 0;             // 0 idle, 1 a call runs, 2 off: a slot is held

// hostResponseHeader's checks without its quarantine: 0, or its protocol code.
static uint32_t rpmbHeaderFault (const uint8_t *rsp, uint8_t type, uint8_t lun, uint8_t tag)
{
  if (rsp[0] != type) return 1;
  if (rsp[3] != tag) return 2;
  if (rsp[2] != lun) return 3;
  if (rsp[8] || ((unsigned (rsp[10]) << 8) | rsp[11]) > 512 - 32) return 4;
  return 0;
}

// hostProtocolError's record without its quarantine. Code 8 (RPMB only): a descriptor shorter than the field read or of another IDN,
// or no RPMB size or reliable write size.
static IOReturn rpmbReject (uint32_t reason)
{
  gRootDiagnostic.protocol = reason;
  return recordTransport (kIOReturnIOError, gRootDiagnostic.ocs);
}

// QUERY READ DESCRIPTOR of (idn, index). On success *desc points at the descriptor in the slot's response area, valid until the slot's
// next command, with at least `need` bytes by both the data segment length and its bLength.
static IOReturn rpmbDescriptor (const UfsSlot &slot, uint8_t idn, uint8_t index, unsigned need, const uint8_t **desc)
{
  if (!hostClearUcd (slot, false)) return kIOReturnNotReady;
  uint8_t *ucd = slot.ucd;
  const uint8_t tag = static_cast<uint8_t> (slot.entry);
  ucd[0] = 0x16;                      // QUERY REQUEST
  ucd[3] = tag;
  ucd[5] = 0x01;                      // standard read request
  ucd[12] = 0x01;                     // READ DESCRIPTOR
  ucd[13] = idn;
  ucd[14] = index;
  ucd[19] = kRpmbDescriptorMax;       // LENGTH (big endian; byte 18 stays 0)
  uint64_t deadline = 0;
  uint32_t ocs = 0xf;
  IOReturn status = hostIssue (slot, 0, 0, kRpmbTimeoutUs, &deadline, &ocs, nullptr, 0, nullptr, false);
  if (status == kIOReturnSuccess) status = hostAwait (slot, 0, deadline, &ocs, nullptr, 0, false);
  if (status != kIOReturnSuccess) return status;
  const uint8_t *rsp = ucd + kRspOffset;
  if (uint32_t reason = rpmbHeaderFault (rsp, 0x36, 0, tag)) return rpmbReject (reason);
  if (rsp[12] != 0x01 || rsp[13] != idn || rsp[14] != index || rsp[15]) return rpmbReject (5);
  if (rsp[6]) {                       // query response code: the device refused the read
    gRootDiagnostic.result = static_cast<uint32_t> (kIOReturnError);
    return kIOReturnError;
  }
  const unsigned length = (unsigned (rsp[10]) << 8) | rsp[11];
  if (length < need || length > kRpmbDescriptorMax || rsp[32] < need || rsp[33] != idn) return rpmbReject (8);
  *desc = rsp + 32;
  return kIOReturnSuccess;
}

// One SCSI command to the RPMB LU, checked as hostScsiAwait checks but without its quarantine. 0 on GOOD; kIOReturnNotReady for any
// other status (in *scsiStatus), with *attention set for CHECK CONDITION with sense key UNIT ATTENTION; else the issue's, wait's or
// check's error.
static IOReturn rpmbScsiOnce (const UfsSlot &slot, const uint8_t *cdb, unsigned cdbLength, unsigned direction, uint32_t dataBytes,
                              bool *attention, uint32_t *scsiStatus)
{
  *attention = false;
  uint64_t deadline = 0;
  uint32_t &scsi = *scsiStatus;
  uint32_t ocs = 0xf;
  scsi = 0xffff;
  IOReturn status = hostScsiIssue (slot, kRpmbLun, cdb, cdbLength, direction, dataBytes, kRpmbTimeoutUs, &deadline, &scsi,
                                   nullptr, 0, nullptr, false);
  if (status == kIOReturnSuccess) status = hostAwait (slot, dataBytes, deadline, &ocs, nullptr, direction, false);
  if (status != kIOReturnSuccess) return status;
  const uint8_t *rsp = slot.ucd + kRspOffset;
  if (uint32_t reason = rpmbHeaderFault (rsp, 0x21, kRpmbLun, static_cast<uint8_t> (slot.entry))) return rpmbReject (reason);
  scsi = (uint32_t (rsp[6]) << 8) | rsp[7];
  gRootDiagnostic.scsi = scsi;
  gRootDiagnostic.residual = loadBe32 (rsp + 12);
  unsigned key = 0;
  const unsigned length = (unsigned (rsp[10]) << 8) | rsp[11];
  if (length) {
    const unsigned senseLength = (unsigned (rsp[32]) << 8) | rsp[33];
    if (length < 2 || senseLength > length - 2) return rpmbReject (4);
    const uint8_t *sense = rsp + 34;
    if (senseLength >= 14 && ((sense[0] & 0x7f) == 0x70 || (sense[0] & 0x7f) == 0x71)) {
      key = static_cast<unsigned> (sense[2] & 15);
      gRootDiagnostic.sense = (uint32_t (key) << 16) | (uint32_t (sense[12]) << 8) | sense[13];
    } else if (senseLength >= 4 && ((sense[0] & 0x7f) == 0x72 || (sense[0] & 0x7f) == 0x73)) {
      key = static_cast<unsigned> (sense[1] & 15);
      gRootDiagnostic.sense = (uint32_t (key) << 16) | (uint32_t (sense[2]) << 8) | sense[3];
    }
  }
  if (!scsi && ((rsp[1] & 0x60) || gRootDiagnostic.residual)) return rpmbReject (6);
  if (!scsi) return kIOReturnSuccess;
  *attention = scsi == 0x02 && key == 6;
  gRootDiagnostic.result = static_cast<uint32_t> (kIOReturnNotReady);
  return kIOReturnNotReady;
}

// rpmbScsiOnce, sent again while the device answers BUSY or TASK SET FULL, as block I/O is (hostRetryable: up to kBusyRetries times
// after short pauses, counted in gBusyRetries). Such a command was not accepted, so sending it again does not repeat a write.
static IOReturn rpmbScsi (const UfsSlot &slot, const uint8_t *cdb, unsigned cdbLength, unsigned direction, uint32_t dataBytes,
                          bool *attention)
{
  IOReturn status;
  uint32_t scsi = 0xffff;
  for (unsigned attempt = 0;; ++attempt) {
    status = rpmbScsiOnce (slot, cdb, cdbLength, direction, dataBytes, attention, &scsi);
    if (!hostRetryable (status, scsi, attempt)) break;
  }
  return status;
}

static IOReturn rpmbBegin (void)
{
  if (gHost.poisoned || !gHost.ready || gHostPanic || gSlotCount < 3) return kIOReturnNotReady;
  uint32_t idle = 0;
  if (!__atomic_compare_exchange_n (&gRpmbState, &idle, 1U, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
    return idle == 2 ? kIOReturnNotReady : kIOReturnBusy;
  }
  return kIOReturnSuccess;
}

// The slot goes back to the pool unless the controller may still own it: its last command was not seen complete, or its doorbell
// bit is set.
static void rpmbEnd (const UfsSlot &slot, bool pooled)
{
  const bool held = (__atomic_load_n (&gOutstanding, __ATOMIC_ACQUIRE) & slot.bit) || (read32 (gHost.hc, 0x58) & slot.bit);
  if (!held) hostSlotGive (slot, pooled);
  __atomic_store_n (&gRpmbState, held ? 2U : 0U, __ATOMIC_RELEASE);
}

// The RPMB size in 512-byte sectors and bRPMB_ReadWriteSize (frames per SECURITY PROTOCOL command), as rpmb_ufs.c reads them: Device
// descriptor wSpecVersion (bytes 16-17), Geometry descriptor byte 23, RPMB unit descriptor. Before UFS 3.0 the size is the unit's
// qLogicalBlockCount (bytes 11-18) of 256-byte blocks, halved; from 3.0 on, region 0's bRPMBRegion0Size (byte 19) in 128 KiB units.
// Then up to three TEST UNIT READY to the LU, to clear the unit attention a power-on or reset leaves (rpmb_ufs.c sends REQUEST SENSE).
static IOReturn hostRpmbInfo (uint32_t *sectors512, uint32_t *relWrCount)
{
  if (!sectors512 || !relWrCount) return kIOReturnBadArgument;
  IOReturn status = rpmbBegin ();
  if (status != kIOReturnSuccess) return status;
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  const uint8_t *desc = nullptr;
  uint32_t spec = 0, rel = 0;
  uint64_t sectors = 0;
  status = rpmbDescriptor (slot, 0x00, 0, 18, &desc);
  if (status == kIOReturnSuccess) {
    spec = (uint32_t (desc[16]) << 8) | desc[17];
    status = rpmbDescriptor (slot, 0x07, 0, 24, &desc);
  }
  if (status == kIOReturnSuccess) {
    rel = desc[23];
    status = rpmbDescriptor (slot, 0x02, kRpmbLun, spec < 0x300 ? 19 : 20, &desc);
  }
  if (status == kIOReturnSuccess) {
    sectors = spec < 0x300 ? ((uint64_t (loadBe32 (desc + 11)) << 32) | loadBe32 (desc + 15)) / 2 : uint64_t (desc[19]) * 256;
    if (!rel || !sectors || sectors > 0xffffffffULL) status = rpmbReject (8);
  }
  if (status == kIOReturnSuccess) {
    const uint8_t tur[6] = {};
    bool attention = true;
    for (unsigned attempt = 0; attempt < 3 && attention; ++attempt) status = rpmbScsi (slot, tur, 6, 0, 0, &attention);
  }
  if (status == kIOReturnSuccess) {
    *sectors512 = static_cast<uint32_t> (sectors);
    *relWrCount = rel;
  }
  rpmbEnd (slot, pooled);
  return status;
}

// SECURITY PROTOCOL OUT (toDevice, 0xB5) or IN (0xA2) of `frames` 512-byte RPMB frames, protocol 0xEC, protocol specific 0x0001,
// through the slot's data area: buf is only read for OUT, written only after a successful IN, and may be unaligned. A UNIT ATTENTION
// is retried once (and BUSY or TASK SET FULL as rpmbScsi retries them).
static IOReturn hostRpmbTransfer (bool toDevice, void *buf, uint32_t frames)
{
  if (!buf || frames < 1 || frames > kDataMax / 512) return kIOReturnBadArgument;
  IOReturn status = rpmbBegin ();
  if (status != kIOReturnSuccess) return status;
  bool pooled;
  const UfsSlot slot = hostSlotTake (&pooled);
  const uint32_t bytes = frames * 512;
  if (toDevice) memcpy (slot.data, buf, bytes);
  const uint8_t cdb[12] = { static_cast<uint8_t> (toDevice ? 0xb5 : 0xa2), 0xec, 0x00, 0x01, 0, 0, uint8_t (bytes >> 24),
                            uint8_t (bytes >> 16), uint8_t (bytes >> 8), uint8_t (bytes), 0, 0 };
  bool attention = false;
  for (unsigned attempt = 0; attempt < 2; ++attempt) {
    status = rpmbScsi (slot, cdb, 12, toDevice ? 1U : 2U, bytes, &attention);
    if (!attention) break;
  }
  if (status == kIOReturnSuccess && !toDevice) memcpy (buf, slot.data, bytes);
  rpmbEnd (slot, pooled);
  return status;
}

// Stop the queue, let `setUp` change what it uses (the request list, the stream's SMMU bank), start it again and prove it with a NOP.
// RootQueue.h comes before this file. Only for bring-up, after the coherence probe: one command at a time has run, and it is complete or given up on. A command the
// controller still holds is taken off the doorbell (UTRLCLR, a zero bit clears, as Linux ufshcd_utrl_clear) and the status it left is
// acknowledged: there is no host controller reset here, so a fatal error the controller does not get over shows in the NOP. The host
// stays quarantined, or becomes so, unless all of it worked.
template <class SetUp>
static bool hostRestartQueue (const char **why, SetUp setUp)
{
  gHost.ready = false;
  gHost.poisoned = true;
  const uint32_t stuck = read32 (gHost.hc, 0x58);
  if (stuck) {
    hostWrite (0x5c, ~stuck);
    if (!hostWaitRegister (0x58, 0xffffffffU, 0)) {
      recordTransport (kIOReturnTimeout, 15);
      *why = "request list clear";
      return false;
    }
  }
  hostWrite (0x20, read32 (gHost.hc, 0x20));
  __atomic_store_n (&gOutstanding, 0U, __ATOMIC_RELEASE);
  if (!hostStopQueue (why)) return false;
  setUp ();
  if (!hostStartQueue (why)) return false;
  gHost.poisoned = false;
  gHost.ready = true;
  if (hostNop () != kIOReturnSuccess) {
    gHost.ready = false;
    gHost.poisoned = true;
    *why = "NOP OUT after a queue restart";
    return false;
  }
  return true;
}

// Whether the controller's DMA snoops the CPU caches: read LBA 1 three times into a page (`probe`, one physical page at `phys`) whose
// cache lines the CPU has just dirtied, with no maintenance of that page (gUfsProbing), and compare with the block read before (`ref`).
// gUfsCoherent is set only at the end. False with the host not quarantined: the commands worked, the data did not come through the caches.
template <class Faulted>
static bool hostProbeSnoop (uint8_t *probe, uint64_t phys, const uint8_t *ref, Faulted faulted)
{
  const uint8_t fills[3] = { 0x5A, 0xA5, 0x3C };
  bool ok = true;
  gUfsCoherent = false;
  gUfsProbing = true;
  for (unsigned r = 0; ok && r < 3; ++r) {
    // Dirty every 64-byte cache line in CPU L1/L2 without cleaning to DRAM.
    memset (probe, fills[r], 4096);
    ufsCoherentRelease ();
    const UfsPrd prd = { phys, 4096U };
    bool pooled = false;
    const UfsSlot slot = hostSlotTake (&pooled);
    const uint8_t cdb[10] = { 0x28, 0, 0, 0, 0, 1, 0, 0, 1, 0 };
    uint32_t scsi = 0;
    const IOReturn st = hostScsiDir (slot, 0, cdb, 10, 2U, 4096U, 1000000U, &scsi, &prd, 1U, probe);
    hostSlotGive (slot, pooled);
    if (st != kIOReturnSuccess || scsi != 0 || faulted () || memcmp (probe, ref, 4096) != 0) ok = false;
  }
  gUfsProbing = false;
  if (!ok) cacheCivac (probe, 4096);
  gUfsCoherent = ok && !gHost.poisoned;
  return gUfsCoherent;
}
