// SPDX-License-Identifier: BSD-2-Clause-Patent
// Plan before any SMMU write. Interface register facts: ARM SMMUv2.
struct UfsSmmuPlan {
  unsigned slot = 0xffffffffU, bank = 0, pages = 0;
  uint32_t smr = 0, s2cr = 0;
  bool reuse = false;   // the stream already sits on this bank, a clean bypass: keep it
  bool move = false;    // the stream's own entry is valid: set the bank up afresh, then point the entry at it
  const char *error = nullptr;
};
// ARM IHI 0062D.c sections 1.6 and 3.7: VA64=0 still rejects inputs above
// 32 bits with SCTLR.M=0. With VA64=1 the bypass range is bounded by all
// three hardware widths, not TCR2.PASize (which only limits translation).
static unsigned ufsSmmuAddressBits(unsigned code)
{
  switch (code) {
    case 0: return 32; case 1: return 36; case 2: return 40;
    case 3: return 42; case 4: return 44; case 5: return 48;
    default: return 0;
  }
}
// One attempt with a given context bank (counted from the top). The caller falls back to lower banks when this one is held by another stream.
// `movable`: with a nonzero count, our stream's own entry may be taken off any of that many banks at the top, or its bank be reset.
template <class Read>
static UfsSmmuPlan planUfsSmmuBank(uint16_t stream, uint64_t dma, uint64_t bytes, Read read, unsigned bankFromTop, unsigned movable = 0)
{
  UfsSmmuPlan p;
  uint32_t idr0 = read(0x20), idr2 = read(0x28);
  unsigned count = idr0 & 255;
  if (!(idr0 & (1U << 30)) || !(idr2 & (1U << 12))) {
    p.error = "SMMU AArch64 stage 1 unsupported"; return p;
  }
  for (unsigned shift = 0; shift <= 8; shift += 4) {
    unsigned bits = ufsSmmuAddressBits((idr2 >> shift) & 15);
    if (!bits || !bytes || dma >= (1ULL << bits) || bytes > (1ULL << bits) - dma) {
      p.error = "DMA exceeds SMMU address width"; return p;
    }
  }
  uint32_t idr1 = read(0x24);
  unsigned banks = idr1 & 255;
  p.pages = 1U << (((idr1 >> 28) & 7) + 1);
  if ((idr1 >> 31) || !count || p.pages > 128 || banks < 2 || banks > 128 ||
      (p.pages + banks) * 4096 > 0xd0000) {
    p.error = "unsupported SMMU geometry"; return p;
  }
  if (count > 128) count = 128; // Firmware's reliably accessible groups only.
  if (bankFromTop >= banks - 1) {p.error = "no free context bank"; return p;}
  p.bank = banks - 1 - bankFromTop;
  unsigned matches = 0;
  for (unsigned i = 0; i < count; ++i) {
    uint32_t smr = read(0x800 + 4 * i);
    if (!(smr & 0x80000000U)) {
      if (!p.reuse && !p.move) p.slot = i;
      continue;
    }
    uint32_t s2cr = read(0xc00 + 4 * i);
    uint32_t mask = (smr >> 16) & 0x7fff;
    bool match = ((smr ^ stream) & 0xffff & ~mask) == 0;
    bool translates = ((s2cr >> 16) & 3) == 0;
    bool ourBank = translates && (s2cr & 255) == p.bank;
    bool canMove = translates && (s2cr & 255) < banks && (s2cr & 255) + movable >= banks;
    if (match) {
      ++matches;
      if (matches > 1 || mask || (!ourBank && !canMove)) {
        p.slot = i; p.smr = smr; p.s2cr = s2cr;
        p.error = "conflicting UFS stream mapping"; return p;
      }
      p.reuse = ourBank; p.move = !ourBank; p.slot = i;
    } else if (ourBank) {
      p.slot = i; p.smr = smr; p.s2cr = s2cr;
      p.error = "reserved context bank already used"; return p;
    }
  }
  uint32_t sctlr = read((p.pages + p.bank) * 4096);
  const bool leftover = p.reuse && (sctlr || read(0x1000 + 4 * p.bank) != 0x10000 || (read(0x1800 + 4 * p.bank) & ~1U));
  if (leftover && movable) {
    // Stage 1 of an earlier run on a bank that only our stream uses (checked above): reset it.
    p.reuse = false; p.move = true;
  } else if ((sctlr & 1) || leftover) {
    p.error = "reserved context bank not bypass"; return p;
  }
  if (p.slot == 0xffffffffU) p.error = "no free stream-match group";
  return p;
}

// The UFS stream's context bank: the top bank first. A stream mapping left behind by an earlier run (or by another OS that used the SMMU before a
// warm reset) can still point another stream at that bank; rather than refuse to boot, the next banks down are tried, each held to the same checks
// (no other valid stream maps it, translation off). When none will do and a dedicated bank was asked for (startFromTop), the banks are gone through
// once more and our own stream's entry may be moved: a warm reset leaves it on the bank an earlier run took, which that search skips or refuses.
// Only an unmasked single entry on a bank this search hands out, or on one above it, moves. Any other refusal (a mapping of our stream elsewhere, no
// free group, unsupported geometry) is final and is reported as the first attempt saw it.
template <class Read>
static UfsSmmuPlan planUfsSmmu(uint16_t stream, uint64_t dma, uint64_t bytes, Read read, unsigned startFromTop = 0)
{
  enum {kBankAttempts = 8};
  UfsSmmuPlan first = planUfsSmmuBank(stream, dma, bytes, read, startFromTop);
  if (!first.error) return first;
  // "conflicting" is retried too: our own stream may already sit on a lower bank from an earlier run that had to fall back.
  auto retryable = [](const char *e) {
    return !__builtin_strcmp(e, "reserved context bank already used") || !__builtin_strcmp(e, "reserved context bank not bypass") ||
           !__builtin_strcmp(e, "conflicting UFS stream mapping");
  };
  if (!retryable(first.error)) return first;
  for (unsigned attempt = 1; attempt < kBankAttempts; ++attempt) {
    UfsSmmuPlan next = planUfsSmmuBank(stream, dma, bytes, read, startFromTop + attempt);
    if (!next.error) return next;
    if (!retryable(next.error)) break;
  }
  for (unsigned attempt = 0; startFromTop && attempt < kBankAttempts; ++attempt) {
    UfsSmmuPlan next = planUfsSmmuBank(stream, dma, bytes, read, startFromTop + attempt, startFromTop + kBankAttempts);
    if (!next.error) return next;
    if (!retryable(next.error)) break;
  }
  return first;
}

// The caller must first quiesce the UFS queue. The planner refuses other
// streams sharing this bank and enabled translation; the only context disabled
// here is one that our stopped stream alone used (a moved plan). Write callbacks
// must complete an MMIO barrier before return.
template <class Read, class Write>
static const char *configureUfsSmmu(const UfsSmmuPlan &p, uint16_t stream, Read read, Write write)
{
  if (p.error) return p.error;
  unsigned cb = (p.pages + p.bank) * 4096;
  if (!p.reuse) write(cb, 0);
  if (read(cb) != 0) return "SMMU bypass disable readback";
  // Set VA64 before exposing a newly allocated stream. Repair an exclusive
  // existing 32-bit bypass too; do not silently reuse the faulty state.
  if (read(0x1800 + 4 * p.bank) != 1) write(0x1800 + 4 * p.bank, 1);
  if (!p.reuse) write(0x1000 + 4 * p.bank, 0x10000);
  if (read(0x1800 + 4 * p.bank) != 1 || read(0x1000 + 4 * p.bank) != 0x10000 || read(cb) != 0)
    return "SMMU VA64 bypass readback";
  if (!p.reuse) {
    write(0xc00 + 4 * p.slot, p.bank);
    if (read(0xc00 + 4 * p.slot) != p.bank) return "SMMU stream context readback";
    if (!p.move) write(0x800 + 4 * p.slot, 0x80000000U | stream);
  }
  if (read(0x800 + 4 * p.slot) != (0x80000000U | stream) ||
      read(0xc00 + 4 * p.slot) != p.bank)
    return "SMMU stream mapping readback";
  return nullptr;
}
// Stage-1 36-bit (64 GiB) 1 GiB-block WB-IS identity mapping for dma-coherent UFS stream 0x60:
// Uses the self-referencing L0->L1 pattern proven by dpuEnable() (i564) on SM8550 apps_smmu:
//   l1[0] = tblPa | 3 (Table descriptor: if HW starts at Level 0, IA[47:39]==0 walks back to l1 as Level 1)
//   l1[1] = 0 (no DRAM below 0x80000000 on SM8550)
//   l1[2..63] = (g << 30) | kUfsSmmuBlockWbIs (2 GiB..64 GiB 1:1 WB-IS blocks, covering all low & high DRAM).
// Leaves CBAR=0x10000 untouched (same as proven Wi-Fi WB-IS setup) and sets MAIR0=0xff + SH=InnerShareable.
static constexpr uint32_t kUfsSmmuTcr36 = 28U | (1U << 23);                        // T0SZ=28 (36-bit), EPD1=1, 4K granule, NC walks
static constexpr uint32_t kUfsSmmuMairWb = 0xffU;                                  // AttrIndx 0: Normal Inner/Outer WB-RWA
static constexpr uint32_t kUfsSmmuSctlrOn = 1U | (1U << 5) | (1U << 6);            // M | CFRE | CFIE
static constexpr uint32_t kUfsSmmuFaults = 0xc00001feU;
static constexpr uint64_t kUfsSmmuBlockWbIs = (1ULL << 11) | (1ULL << 10) | (3ULL << 8) | (1ULL << 6) | 1ULL; // nG|AF|SH=IS|AP=RW|Block

static inline bool ufsSmmuSupports36BitStage1(uint32_t idr0, uint32_t idr2, uint32_t *tcr2Out)
{
  if (!(idr0 & (1U << 30)) || !(idr2 & (1U << 12))) return false;
  const unsigned ias = ufsSmmuAddressBits(idr2 & 15U);
  const unsigned oasCode = (idr2 >> 4) & 15U;
  const unsigned oas = ufsSmmuAddressBits(oasCode);
  const unsigned ubs = ufsSmmuAddressBits((idr2 >> 8) & 15U);
  if (ias < 36 || oas < 36 || ubs < 36) return false;
  if (tcr2Out) {
    const uint32_t paSize = oasCode < 5U ? oasCode : 5U;
    *tcr2Out = paSize | (7U << 15); // PASIZE=OAS, SEP=7 (upstream zero-extend)
  }
  return true;
}

static inline void ufsSmmuFillIdentityL1(uint64_t *l1, uint64_t tblPa)
{
  for (unsigned i = 0; i < 512; ++i) l1[i] = 0;
  l1[0] = (tblPa & ~0xfffULL) | 3ULL;
  for (uint64_t g = 2; g < 64; ++g) l1[g] = (g << 30) | kUfsSmmuBlockWbIs;
}

// UFSHCI 2.1/3.1/4.0 Auto-Hibernate Idle Timer (CAP 0x00 bit 23, AHIT 0x18).
static constexpr uint32_t kUfsCapAutoHibern8 = (1U << 23);
static constexpr uint32_t kUfsAhitMaxMs = 1000U;
static inline uint32_t ufsAhitEncodeMs (uint32_t ms)
{
  if (ms == 0U) return 0U;
  if (ms > kUfsAhitMaxMs) ms = kUfsAhitMaxMs;
  return (3U << 10) | (ms & 0x3ffU);   // scale 3 = 1 ms
}
static inline uint32_t ufsAhitDecodeMs (uint32_t reg)
{
  const uint32_t timer = reg & 0x3ffU;
  const uint32_t scale = (reg >> 10) & 0x7U;
  if (timer == 0U || scale > 5U) return 0U;
  if (scale == 3U) return timer;
  if (scale == 4U) return timer * 10U;
  if (scale == 5U) return timer * 100U;
  if (scale == 2U) return timer / 10U;
  if (scale == 1U) return timer / 100U;
  return timer / 1000U;
}
