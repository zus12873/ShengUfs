// SPDX-License-Identifier: BSD-2-Clause-Patent
// Real production commands with a deterministic DMA/HC fault fixture.
#include "RootCommandsBridge.cpp"
#include <array>
#include <algorithm>
#include <string>
#include <vector>
enum class Fault { None, Empty, Type, Tag, Lun, Query, Residual, Underflow,
  Oversize, SenseLength, CheckCondition, Timeout, Fatal, Stop, Start, HighBase, Busy, TaskSetFull, UnitAttention };
static unsigned busyLeft;      // Busy/TaskSetFull: commands answered with that status before the device accepts again
static unsigned attentionLeft; // UnitAttention: SCSI commands answered with CHECK CONDITION, UNIT ATTENTION before GOOD again
// The RPMB well-known LU (0xC4): the last SECURITY PROTOCOL OUT and IN as the device saw them (CDB, UPIU flags, expected length), the
// frames it was sent and those it returns, its TEST UNIT READY commands, every SCSI opcode rung, and the descriptors QUERY READ
// DESCRIPTOR returns (Device 0x00, Geometry 0x07, RPMB unit 0x02 index 0xC4) with the (IDN, index) of each query.
struct RpmbSeen { uint8_t cdb[12]; uint8_t flags; uint32_t expected; };
static RpmbSeen rpmbOutSeen, rpmbInSeen;
static std::vector<uint8_t> rpmbOut, rpmbIn, opcodes;
static unsigned rpmbTur;
static std::vector<uint8_t> descriptors[3];
static std::vector<std::pair<uint8_t,uint8_t>> queried;
static unsigned lastSlot;      // the slot of the last command rung
static std::vector<uint8_t> written;   // the data of the last WRITE(10)
static Fault fault;
static std::array<uint8_t,kDmaBytes> device;
static std::array<uint32_t,64> registers;
static uint64_t now;
static unsigned writes, releases;
static bool dataAcquired;     // a data area was taken back from the device (the descriptor and the request list line are smaller)
static bool released;
static bool snoops;           // the device's DMA sees the CPU caches (the memory image itself), as a WB-IS stream of a coherent master
static bool staleCommand;     // a doorbell rang while the device's memory did not hold the command: it fetches zeros and never answers

static uint64_t io(unsigned op,uint64_t address,uint64_t value,void *bytes)
{
  if (op==0) return registers.at(address/4);
  if (op==1) {
    ++writes;
    if (address==0x20) registers[address/4]&=~uint32_t(value);
    else if (address==0x5c) registers[0x58/4]&=uint32_t(value);   // UTRLCLR: a zero bit takes that command off the doorbell
    else if (!(address==0x60 && ((fault==Fault::Stop && !value) || (fault==Fault::Start && value))) &&
             !(address==0x54 && fault==Fault::HighBase)) registers.at(address/4)=uint32_t(value);
    if (address==0x58) {
      if (snoops) { memcpy(device.data(), memory, sizeof(memory)); }
      else if (!gUfsCoherent) { assert(released); }
      released=false;
      // Exactly one doorbell bit, of an even request list entry (RootTransportLayout.h).
      assert(value && !(value&(value-1)));
      const unsigned entry=unsigned(__builtin_ctz(uint32_t(value)));
      assert(entry%2==0 && entry/2<kRegionSlots);
      const unsigned slot=entry/2; lastSlot=slot;
      // The entry points at this slot's command descriptor.
      const uint8_t *utrd=device.data()+ufsSlotUtrdOffset(slot);
      uint64_t ucd=*reinterpret_cast<const uint32_t *>(utrd+16)|uint64_t(*reinterpret_cast<const uint32_t *>(utrd+20))<<32;
      if (!snoops && memcmp(utrd,memory+ufsSlotUtrdOffset(slot),32)) { staleCommand=true; return 0; }
      assert(ucd==gHost.phys+ufsSlotUcdOffset(slot));
      if (fault==Fault::Fatal) { registers[0x20/4]=0x20000; return 0; }
      registers[0x58/4]=0;
      if (fault==Fault::Timeout) return 0;
      uint8_t *cmd=device.data()+ufsSlotUcdOffset(slot), *rsp=cmd+kRspOffset;
      if (cmd[0]==1) assert(cmd[3]==entry);            // SCSI task tag: the request list entry
      assert(gSlotOpcode[slot]==cmd[cmd[0]==1?16:12]);   // the log's record of the command in flight
      std::fill(rsp,rsp+512,0);
      uint8_t *data=device.data()+ufsSlotDataOffset(slot);
      if (cmd[0]==1) opcodes.push_back(cmd[16]);
      if (cmd[0]==1 && cmd[16]==0x2a) {                 // WRITE(10): keep what the data area held
        const uint32_t n=uint32_t(cmd[23])<<8|cmd[24];
        written.assign(device.data()+ufsSlotDataOffset(slot),device.data()+ufsSlotDataOffset(slot)+n*4096);
      }
      if (cmd[0]==1 && cmd[16]==0xb5) {                 // SECURITY PROTOCOL OUT: keep the frames the data area held
        assert(cmd[2]==0xc4);
        memcpy(rpmbOutSeen.cdb,cmd+16,12); rpmbOutSeen.flags=cmd[1]; rpmbOutSeen.expected=loadBe32(cmd+12);
        rpmbOut.assign(data,data+loadBe32(cmd+22));
      }
      if (cmd[0]==1 && cmd[16]==0x00 && cmd[2]==0xc4) ++rpmbTur;
      if (!(cmd[0]==1 && (cmd[16]==0x2a || cmd[16]==0xb5))) memset(data,0x7b+slot,kDataMax);   // a write leaves its buffer
      if (cmd[0]==1 && cmd[16]==0xa2) {                 // SECURITY PROTOCOL IN: return the frames the device holds
        assert(cmd[2]==0xc4);
        memcpy(rpmbInSeen.cdb,cmd+16,12); rpmbInSeen.flags=cmd[1]; rpmbInSeen.expected=loadBe32(cmd+12);
        memcpy(data,rpmbIn.data(),std::min<size_t>(rpmbIn.size(),loadBe32(cmd+22)));
      }
      *reinterpret_cast<uint32_t *>(device.data()+ufsSlotUtrdOffset(slot)+8)=0;
      if (fault==Fault::Empty) return 0;
      memcpy(rsp,cmd,32); rsp[0]=cmd[0]+0x20; rsp[1]=0;
      if (cmd[0]==1) putBe32(rsp+12,0);
      if (cmd[0]==0x16) putBe32(rsp+20,0x11);
      if (cmd[0]==0x16 && cmd[12]==0x01) {             // READ DESCRIPTOR: the descriptor in the data segment, up to LENGTH bytes
        assert(cmd[5]==0x01 && !cmd[10] && !cmd[11]);
        queried.emplace_back(cmd[13],cmd[14]);
        const int which=cmd[13]==0x00 ? 0 : cmd[13]==0x07 ? 1 : cmd[13]==0x02 && cmd[14]==0xc4 ? 2 : -1;
        assert(which>=0);
        const std::vector<uint8_t> &d=descriptors[which];
        const unsigned n=std::min<unsigned>(unsigned(d.size()),unsigned(cmd[18])<<8|cmd[19]);
        memcpy(rsp+32,d.data(),n); rsp[10]=uint8_t(n>>8); rsp[11]=uint8_t(n);
      }
      if (fault==Fault::Type) rsp[0]=0x3f;
      if (fault==Fault::Tag) ++rsp[3];
      if (fault==Fault::Lun) ++rsp[2];
      if (fault==Fault::Query) ++rsp[13];
      if (fault==Fault::Residual) putBe32(rsp+12,4096);
      if (fault==Fault::Underflow) rsp[1]=0x20;
      if (fault==Fault::Oversize) rsp[10]=0xff;
      if (fault==Fault::SenseLength) { rsp[11]=2; rsp[33]=18; }
      if ((fault==Fault::Busy || fault==Fault::TaskSetFull) && busyLeft) { --busyLeft; rsp[7]=fault==Fault::Busy?0x08:0x28; }
      if (fault==Fault::CheckCondition) {
        rsp[7]=2; rsp[11]=20; rsp[33]=18; rsp[34]=0x70;
        rsp[36]=6; rsp[46]=0x29; rsp[47]=0;
      }
      if (fault==Fault::UnitAttention && attentionLeft && cmd[0]==1) {
        --attentionLeft; rsp[7]=2; rsp[11]=20; rsp[33]=18; rsp[34]=0x70; rsp[36]=6; rsp[46]=0x29; rsp[47]=0;
      }
      if (snoops) { memcpy(memory, device.data(), sizeof(memory)); }
    }
  }
  if (op==2 || op==3) {
    assert(address>=gHost.phys && address-gHost.phys+value<=device.size());
    auto at=device.data()+(address-gHost.phys);
    if (op==2) { ++releases; memcpy(at,bytes,value); released=true; }
    else { memcpy(bytes,at,value); if (value>=4096) dataAcquired=true; }
  }
  if (op==4) return now;
  if (op==5) now+=value;
  return 0;
}
static void reset(Fault f=Fault::None)
{
  snoops=staleCommand=false;
  fault=f; device.fill(0); registers.fill(0); now=0; writes=releases=0; released=false; dataAcquired=false;
  registers[0x34/4]=1; registers[0x30/4]=15; registers[0x60/4]=1;
  attentionLeft=0; rpmbTur=0; rpmbOutSeen=rpmbInSeen=RpmbSeen{};
  rpmbOut.clear(); rpmbIn.clear(); opcodes.clear(); queried.clear();
  // UFS 3.1, bRPMB_ReadWriteSize 2, RPMB region 0 of 0x40 * 128 KiB.
  descriptors[0].assign(0x59,0); descriptors[0][0]=0x59; descriptors[0][1]=0x00; descriptors[0][16]=0x03; descriptors[0][17]=0x10;
  descriptors[1].assign(0x57,0); descriptors[1][0]=0x57; descriptors[1][1]=0x07; descriptors[1][23]=2;
  descriptors[2].assign(0x2d,0); descriptors[2][0]=0x2d; descriptors[2][1]=0x02; descriptors[2][2]=0xc4; descriptors[2][19]=0x40;
  ufs_test_reset(io,0x8cb5e9000);
}
static bool noRequestSense() { return std::find(opcodes.begin(),opcodes.end(),0x03)==opcodes.end(); }
static constexpr uint32_t kPool=(1U<<(kRegionSlots-1))-1;   // the free pool of the host model's slots
static void assertQuarantined()
{
  assert(ufs_test_poisoned());
  std::array<uint8_t,kDmaBytes> old; memcpy(old.data(),memory,sizeof(memory));
  unsigned oldWrites=writes, oldReleases=releases;
  uint8_t cdb[6]={}; uint32_t scsi=0, value=0xabcdef;
  assert(ufs_test_nop()!=0);
  assert(ufs_test_query(3,2,&value)!=0 && value==0xabcdef);
  assert(ufs_test_scsi(0,cdb,6,false,0,&scsi)!=0);
  assert(writes==oldWrites && releases==oldReleases);
  assert(!memcmp(old.data(),memory,sizeof(memory)));
}
int main()
{
  reset(); assert(ufs_test_nop()==0);
  uint32_t value=0; assert(ufs_test_query(3,2,&value)==0 && value==0x11);
  std::array<uint8_t,131072> out;
  assert(ufs_test_read(0,1,32,out.data())==0);
  assert(std::all_of(out.begin(),out.end(),[](uint8_t x){return x==0x7b;}));
  assert(dataAcquired && gStagedCommands==1 && gDirectCommands==0);   // the host model has no zero copy
  assert(gSlotOpcode[lastSlot]==0x28 && std::all_of(std::begin(gSlotIssuedAt),std::end(gSlotIssuedAt),[](uint64_t t){return t==0;}));
  assert(*reinterpret_cast<uint32_t *>(device.data()+20)==8);
  assert(*reinterpret_cast<uint32_t *>(device.data()+4096+1024+4)==8);
  assert(ufs_test_read(0,0xffffffffULL,1,out.data())==0); // Last READ(10) LBA is valid.
  auto oldWrites=writes;
  assert(ufs_test_read(0,0xffffffffULL,2,out.data())==kIOReturnBadArgument && writes==oldWrites);
  for (Fault f: {Fault::Empty,Fault::Type,Fault::Tag,Fault::Lun,Fault::Residual,
                Fault::Underflow,Fault::Oversize,Fault::SenseLength,Fault::Timeout,Fault::Fatal}) {
    reset(f); out.fill(0xa5);
    assert(ufs_test_read(0,1,1,out.data())!=0);
    assert(std::all_of(out.begin(),out.end(),[](uint8_t x){return x==0xa5;}));
    assertQuarantined();
    assert(std::all_of(std::begin(gSlotIssuedAt),std::end(gSlotIssuedAt),[](uint64_t t){return t==0;}));   // an ended wait clears it
  }
  reset(Fault::Query); value=0xabcdef;
  assert(ufs_test_query(3,2,&value)!=0 && value==0xabcdef); assertQuarantined();
  reset(Fault::CheckCondition); out.fill(0xa5);
  assert(ufs_test_read(0,1,1,out.data())==kIOReturnNotReady);
  assert(!gHost.poisoned && gRootDiagnostic.sense==0x062900);
  assert(out[0]==0xa5);
  fault=Fault::None; assert(ufs_test_read(0,1,1,out.data())==0);
  reset(); uint8_t cdb[17]={}; uint32_t scsi;
  assert(ufs_test_scsi(0,cdb,17,false,0,&scsi)==kIOReturnBadArgument);
  assert(ufs_test_scsi(0,cdb,6,true,kDataMax+4,&scsi)==kIOReturnBadArgument);
  assert(ufs_test_scsi(0,cdb,6,false,4096,&scsi)==kIOReturnBadArgument); // No writes to media.
  assert(writes==0 && releases==0);
  for (unsigned offset: {0x58U,0x78U}) {
    reset(); registers[offset/4]=1;
    assert(!ufs_test_stop_queue() && writes==0);
  }
  reset(); registers[0x34/4]=0; assert(!ufs_test_stop_queue() && writes==0);
  reset(); registers[0x20/4]=0x20000;
  assert(!ufs_test_stop_queue() && writes==0);
  assert(ufs_test_nop()!=0 && writes==0 && releases==0); assertQuarantined();
  reset(Fault::Stop); assert(!ufs_test_stop_queue() && now>=100000);
  reset(Fault::Start); assert(ufs_test_stop_queue()); assert(!ufs_test_start_queue());
  reset(Fault::HighBase); assert(ufs_test_stop_queue()); assert(!ufs_test_start_queue());
  reset(); assert(ufs_test_stop_queue() && ufs_test_start_queue());
  assert(registers[0x50/4]==0xcb5e9000 && registers[0x54/4]==8);
  // Command slots: each slot's entry, descriptor, tag and data area; the pool; busy retries; the panic slot; one-slot fallback.
  for (unsigned slot=0;slot<kRegionSlots;++slot) {
    reset(); uint8_t read10[10]={0x28,0,0,0,0,1,0,0,1,0}; uint32_t status=0xffff;
    assert(ufs_test_scsi_slot(slot,0,read10,10,4096,&status)==0 && status==0 && lastSlot==slot);
    assert(memory[ufsSlotDataOffset(slot)]==uint8_t(0x7b+slot) && memory[ufsSlotDataOffset(slot)+4095]==uint8_t(0x7b+slot));
  }
  reset();
  assert(ufs_test_slot_count()==kRegionSlots && ufs_test_free_slots()==(1U<<(kRegionSlots-1))-1);   // the last slot is the panic's
  assert(ufs_test_slot_take()==0 && ufs_test_slot_take()==1);
  assert(ufs_test_read(0,7,1,out.data())==0 && lastSlot==2 && out[0]==uint8_t(0x7b+2));   // the first free slot
  assert(ufs_test_free_slots()==(1U<<(kRegionSlots-1))-1-3);                                    // given back after the command
  ufs_test_slot_give(0); ufs_test_slot_give(1);
  assert(ufs_test_store_open(100,64)==1);
  // A write leaves its data to the CPU: only what the device wrote (the response) is taken back after the command.
  dataAcquired=false;
  { std::vector<uint8_t> data(8192,0x55); assert(ufs_test_write(0,110,2,data.data())==0 && written==data); }
  assert(!dataAcquired);
  assert(ufs_test_sync()==0 && ufs_test_free_slots()==(1U<<(kRegionSlots-1))-1);
  reset(Fault::Busy); busyLeft=3; assert(ufs_test_read(0,1,1,out.data())==0 && !gHost.poisoned && gBusyRetries==3);
  reset(Fault::TaskSetFull); busyLeft=5; assert(ufs_test_store_open(100,64)==1);
  { std::vector<uint8_t> data(4096,0x66); assert(ufs_test_write(0,100,1,data.data())==0 && written==data); }
  reset(Fault::Busy); busyLeft=1000; assert(ufs_test_read(0,1,1,out.data())==kIOReturnNotReady && !gHost.poisoned);
  assert(ufs_test_free_slots()==(1U<<(kRegionSlots-1))-1);                                      // a failed command gives its slot back
  reset(); ufs_test_panic(); assert(ufs_test_read(0,1,1,out.data())==0 && lastSlot==kRegionSlots-1);
  assert(ufs_test_free_slots()==(1U<<(kRegionSlots-1))-1);
  reset(); ufs_test_slots(1); assert(ufs_test_slot_count()==1 && ufs_test_free_slots()==1);
  assert(ufs_test_read(0,1,1,out.data())==0 && lastSlot==0 && ufs_test_free_slots()==1);
  ufs_test_panic(); assert(ufs_test_read(0,1,1,out.data())==0 && lastSlot==0);
  // RPMB (well-known LU 0xC4): descriptors, frames, the unit attention and busy retries, and failures that never quarantine the host,
  // except a fatal controller status, which the next root command sees.
  {
    uint32_t sectors=0, rel=0;
    reset(); assert(ufs_test_rpmb_info(&sectors,&rel)==0 && sectors==0x4000 && rel==2 && rpmbTur==1);   // region 0: 0x40 * 256
    assert((queried==std::vector<std::pair<uint8_t,uint8_t>>{{0x00,0},{0x07,0},{0x02,0xc4}}));
    assert(noRequestSense() && ufs_test_free_slots()==kPool && !ufs_test_poisoned());
    // Before UFS 3.0: qLogicalBlockCount of 256-byte blocks, halved.
    reset(); descriptors[0][16]=0x02; descriptors[0][17]=0x10; descriptors[2][19]=0; descriptors[2][17]=0x80;
    assert(ufs_test_rpmb_info(&sectors,&rel)==0 && sectors==0x4000 && rel==2);
    // A power-on unit attention: TEST UNIT READY up to three times.
    reset(Fault::UnitAttention); attentionLeft=2; assert(ufs_test_rpmb_info(&sectors,&rel)==0 && rpmbTur==3);
    reset(Fault::UnitAttention); attentionLeft=3; sectors=rel=0xabcd;
    assert(ufs_test_rpmb_info(&sectors,&rel)==kIOReturnNotReady && rpmbTur==3 && sectors==0xabcd && rel==0xabcd);
    assert(!ufs_test_poisoned() && noRequestSense() && ufs_test_free_slots()==kPool);
    // A descriptor shorter than the field read, of another IDN, or with no reliable write size.
    reset(); descriptors[2].resize(19); descriptors[2][0]=19; assert(ufs_test_rpmb_info(&sectors,&rel)!=0 && rpmbTur==0);
    reset(); descriptors[1][1]=0x08; assert(ufs_test_rpmb_info(&sectors,&rel)!=0 && !ufs_test_poisoned());
    reset(); descriptors[1][23]=0; assert(ufs_test_rpmb_info(&sectors,&rel)!=0 && !ufs_test_poisoned());
    assert(sectors==0xabcd && rel==0xabcd && ufs_test_free_slots()==kPool && ufs_test_read(0,1,32,out.data())==0);
    for (Fault f: {Fault::Empty,Fault::Type,Fault::Tag,Fault::Lun,Fault::Query,Fault::Oversize,Fault::Timeout}) {
      reset(f); assert(ufs_test_rpmb_info(&sectors,&rel)!=0 && sectors==0xabcd && !ufs_test_poisoned() && gHost.ready);
      fault=Fault::None; assert(ufs_test_read(0,1,32,out.data())==0 && !ufs_test_poisoned());
    }
  }
  {
    // Two frames out from an unaligned, const caller buffer (only read), then two back into an unaligned buffer.
    reset(); std::vector<uint8_t> frames(1025), back(1025,0xa5);
    for (size_t i=0;i<frames.size();++i) frames[i]=uint8_t(i*7+1);
    const std::vector<uint8_t> sent(frames);
    const uint8_t *source=frames.data()+1;
    assert(ufs_test_rpmb_transfer(1,const_cast<uint8_t *>(source),2)==0);
    assert(rpmbOut==std::vector<uint8_t>(frames.begin()+1,frames.end()) && frames==sent);
    const uint8_t spo[12]={0xb5,0xec,0x00,0x01,0,0,0x00,0x00,0x04,0x00,0,0}, spi[12]={0xa2,0xec,0x00,0x01,0,0,0x00,0x00,0x04,0x00,0,0};
    assert(!memcmp(rpmbOutSeen.cdb,spo,12) && rpmbOutSeen.flags==0x20 && rpmbOutSeen.expected==1024);
    rpmbIn.resize(1024); for (size_t i=0;i<rpmbIn.size();++i) rpmbIn[i]=uint8_t(i*13+5);
    assert(ufs_test_rpmb_transfer(0,back.data()+1,2)==0);
    assert(back[0]==0xa5 && std::equal(rpmbIn.begin(),rpmbIn.end(),back.begin()+1));
    assert(!memcmp(rpmbInSeen.cdb,spi,12) && rpmbInSeen.flags==0x40 && rpmbInSeen.expected==1024);
    assert((opcodes==std::vector<uint8_t>{0xb5,0xa2}) && ufs_test_free_slots()==kPool);
    // 1 to kDataMax / 512 frames; anything else is refused before the controller is touched.
    assert(ufs_test_rpmb_transfer(1,frames.data(),0)==kIOReturnBadArgument);
    assert(ufs_test_rpmb_transfer(0,back.data(),kDataMax/512+1)==kIOReturnBadArgument);
    const unsigned before=writes; assert(ufs_test_rpmb_transfer(1,nullptr,1)==kIOReturnBadArgument && writes==before);
    std::vector<uint8_t> most(kDataMax,0x3c); assert(ufs_test_rpmb_transfer(1,most.data(),kDataMax/512)==0 && rpmbOut==most);
    // One call at a time.
    const unsigned idle=writes;
    gRpmbState=1; assert(ufs_test_rpmb_transfer(1,frames.data(),1)==kIOReturnBusy && writes==idle); gRpmbState=0;
  }
  {
    // UNIT ATTENTION is retried once.
    std::vector<uint8_t> frame(512,0x42), back(512,0xa5);
    reset(Fault::UnitAttention); attentionLeft=1;
    assert(ufs_test_rpmb_transfer(1,frame.data(),1)==0 && rpmbOut==frame && (opcodes==std::vector<uint8_t>{0xb5,0xb5}));
    reset(Fault::UnitAttention); attentionLeft=1; rpmbIn.assign(512,0x24);
    assert(ufs_test_rpmb_transfer(0,back.data(),1)==0 && back==rpmbIn && (opcodes==std::vector<uint8_t>{0xa2,0xa2}));
    reset(Fault::UnitAttention); attentionLeft=2; back.assign(512,0xa5);
    assert(ufs_test_rpmb_transfer(0,back.data(),1)==kIOReturnNotReady && (opcodes==std::vector<uint8_t>{0xa2,0xa2}));
    assert(back==std::vector<uint8_t>(512,0xa5) && !ufs_test_poisoned() && ufs_test_free_slots()==kPool);
  }
  {
    // BUSY and TASK SET FULL are sent again as block I/O sends them (hostRetryable: up to kBusyRetries times, counted in gBusyRetries).
    std::vector<uint8_t> frame(512,0x42), back(512,0xa5); uint32_t sectors=0, rel=0;
    const uint64_t retried=gBusyRetries;
    reset(Fault::Busy); busyLeft=3;
    assert(ufs_test_rpmb_transfer(1,frame.data(),1)==0 && rpmbOut==frame && (opcodes==std::vector<uint8_t>{0xb5,0xb5,0xb5,0xb5}));
    assert(gBusyRetries==retried+3);
    reset(Fault::TaskSetFull); busyLeft=2; rpmbIn.assign(512,0x24);
    assert(ufs_test_rpmb_transfer(0,back.data(),1)==0 && back==rpmbIn && (opcodes==std::vector<uint8_t>{0xa2,0xa2,0xa2}));
    // The model answers each of the three descriptor queries with one of them too (a query has no SCSI status); TEST UNIT READY gets two.
    reset(Fault::Busy); busyLeft=5; assert(ufs_test_rpmb_info(&sectors,&rel)==0 && rpmbTur==3 && sectors==0x4000 && rel==2);
    // A device that stays busy: kBusyRetries more tries, then the status; nothing copied back, the slot given back, the host usable.
    reset(Fault::Busy); busyLeft=1000; back.assign(512,0xa5);
    assert(ufs_test_rpmb_transfer(0,back.data(),1)==kIOReturnNotReady && opcodes.size()==kBusyRetries+1);
    assert(back==std::vector<uint8_t>(512,0xa5) && !ufs_test_poisoned() && ufs_test_free_slots()==kPool && gRpmbState==0);
    fault=Fault::None; assert(ufs_test_read(0,1,32,out.data())==0 && !ufs_test_poisoned());
  }
  for (int toDevice: {1,0}) {
    // A controller fatal status raised during an RPMB command: the RPMB path only returns the error and holds the slot (the controller
    // may still own it), but the status stays in IS and the next root command quarantines the host. There is no host reset path.
    reset(Fault::Fatal); std::vector<uint8_t> frames(512,0x5a), back(512,0xa5);
    assert(ufs_test_rpmb_transfer(toDevice,toDevice ? frames.data() : back.data(),1)==kIOReturnIOError);
    assert(!ufs_test_poisoned() && gHost.ready && gRpmbState==2 && ufs_test_free_slots()==kPool-1);
    assert(back==std::vector<uint8_t>(512,0xa5));
    const unsigned before=writes; assert(ufs_test_rpmb_transfer(1,frames.data(),1)==kIOReturnNotReady && writes==before);
    fault=Fault::None; out.fill(0xa5);
    assert(ufs_test_read(0,1,1,out.data())==kIOReturnNotReady && out[0]==0xa5);
    assertQuarantined();
  }
  {
    // rpmbEnd's doorbell check alone: a slot whose doorbell bit is already set is refused before its descriptor is touched, so nothing
    // of this call is outstanding, and it is still held because the controller owns it. Block I/O goes on with the other slots.
    uint32_t sectors=0xabcd, rel=0xabcd;
    reset(); registers[0x58/4]=ufsSlot(0).bit;
    assert(ufs_test_rpmb_info(&sectors,&rel)==kIOReturnNotReady && writes==0 && sectors==0xabcd);
    assert(!ufs_test_poisoned() && gRpmbState==2 && ufs_test_free_slots()==kPool-1 && !(gOutstanding&ufsSlot(0).bit));
    assert(ufs_test_read(0,1,32,out.data())==0 && lastSlot==1 && !ufs_test_poisoned());
  }
  for (Fault f: {Fault::CheckCondition,Fault::Residual,Fault::Tag,Fault::SenseLength,Fault::Timeout,
                 Fault::Empty,Fault::Type,Fault::Lun,Fault::Underflow,Fault::Oversize}) {
    for (int toDevice: {1,0}) {
      reset(f); std::vector<uint8_t> frames(1024,0x5a), back(1024,0xa5); rpmbIn.assign(1024,0x11);
      assert(ufs_test_rpmb_transfer(toDevice,toDevice ? frames.data() : back.data(),2)!=0);
      assert(!ufs_test_poisoned() && gHost.ready && noRequestSense());
      assert(std::all_of(back.begin(),back.end(),[](uint8_t x){return x==0xa5;}));   // nothing copied back
      fault=Fault::None; assert(ufs_test_read(0,1,32,out.data())==0 && !ufs_test_poisoned());
      if (f==Fault::Timeout) {
        // A command not seen complete keeps its slot out of the pool and turns RPMB off: the pool loses at most that slot.
        assert(ufs_test_free_slots()==kPool-1);
        const unsigned before=writes; assert(ufs_test_rpmb_transfer(1,frames.data(),2)==kIOReturnNotReady && writes==before);
      } else {
        assert(ufs_test_free_slots()==kPool);
      }
    }
  }
  {
    // Refused without touching the controller: quarantined, not ready, in a panic, or fewer than two pooled slots.
    std::vector<uint8_t> frame(512,0x42); uint32_t sectors=0, rel=0;
    reset(Fault::Timeout); assert(ufs_test_read(0,1,1,out.data())!=0 && ufs_test_poisoned());
    const unsigned oldWrites=writes, oldReleases=releases;
    assert(ufs_test_rpmb_transfer(1,frame.data(),1)==kIOReturnNotReady && ufs_test_rpmb_info(&sectors,&rel)==kIOReturnNotReady);
    assert(writes==oldWrites && releases==oldReleases);
    reset(); gHost.ready=false; assert(ufs_test_rpmb_transfer(1,frame.data(),1)==kIOReturnNotReady && writes==0);
    reset(); ufs_test_panic(); assert(ufs_test_rpmb_transfer(1,frame.data(),1)==kIOReturnNotReady && writes==0);
    for (unsigned count: {1U,2U}) {
      reset(); ufs_test_slots(count); assert(ufs_test_rpmb_transfer(1,frame.data(),1)==kIOReturnNotReady && writes==0);
    }
    reset(); ufs_test_slots(3); assert(ufs_test_rpmb_transfer(1,frame.data(),1)==0 && ufs_test_free_slots()==3);
  }
  {
    // Coherent WB-IS mode: skips UTRD and dataBytes cache maintenance (matches WB-IS SMMU with 32-byte UTRD stride)
    // while keeping slot.ucd cleaned on issue; non-coherent cached mode maintains UTRD + UCD + data.
    reset();
    assert(ufs_test_read(0,1,4,out.data())==0);
    const unsigned nonCohReadReleases = releases;
    assert(nonCohReadReleases == 3);   // UTRD + UCD + data
    reset();
    const unsigned beforeNop = releases;
    assert(ufs_test_nop()==0);
    assert(releases - beforeNop == 2); // UTRD + UCD
    reset();
    ufs_test_set_coherent(1); snoops=true;
    const unsigned beforeCohNop = releases;
    assert(ufs_test_nop()==0);
    assert(releases - beforeCohNop == 1); // UCD only; UTRD uses WB-IS hardware coherency
    const unsigned beforeCohRd = releases;
    dataAcquired = false;
    assert(ufs_test_read(0,1,4,out.data())==0);
    assert(releases - beforeCohRd == 1 && !dataAcquired); // UCD only; UTRD & dataBytes clean/invalidate skipped!
    ufs_test_set_coherent(0);
  }
  // The coherence probe: its page is the data area of the slot it takes, so the device's answer lands there (0x7b + slot 0).
  {
    std::array<uint8_t,4096> ref; ref.fill(0x7b);
    uint8_t *page=memory+ufsSlotDataOffset(0);
    const auto probe=[&]{return ufs_test_probe_snoop(page,gHost.phys+ufsSlotDataOffset(0),ref.data());};
    reset(); snoops=true;
    assert(probe() && gUfsCoherent && !ufs_test_poisoned());
    assert(!memcmp(page,ref.data(),4096) && ufs_test_nop()==0);
    // A controller that does not snoop: the probe says so from the data alone. Its own commands must reach the device all the same;
    // otherwise they time out, quarantine the host and cost the boot.
    reset();
    assert(!probe() && !gUfsCoherent);
    assert(!staleCommand && !ufs_test_poisoned());
    assert(ufs_test_nop()==0 && ufs_test_read(0,1,4,out.data())==0);
    // The same when the device answers the probe with an error.
    reset(Fault::CheckCondition); snoops=true;
    assert(!probe() && !gUfsCoherent && !ufs_test_poisoned());
    // A probe command that never completes, or ends in a fatal status with its doorbell still set, quarantines the host. The queue
    // restart clears the command and the status, lets the caller set up the new list while the queue is stopped, and proves the
    // transport with a NOP before the quarantine is lifted.
    for (Fault f: {Fault::Timeout,Fault::Fatal}) {
      reset(f);
      assert(!probe() && ufs_test_poisoned() && ufs_test_nop()!=0);
      fault=Fault::None;
      bool swapped=false;
      assert(ufs_test_restart_queue([&]{ swapped=true; assert(!registers[0x60/4] && !registers[0x58/4] && ufs_test_poisoned()); }));
      assert(swapped && !ufs_test_poisoned() && gHost.ready && registers[0x60/4]==1 && !(registers[0x20/4]&0x20000));
      assert(!ufs_test_issued() && ufs_test_read(0,1,4,out.data())==0);
    }
    // Still broken after the restart, or a queue that will not stop or start: the quarantine stays.
    reset(Fault::Timeout); assert(!probe());
    assert(!ufs_test_restart_queue([]{}) && ufs_test_poisoned() && !gHost.ready);
    for (Fault f: {Fault::Stop,Fault::Start,Fault::HighBase}) {
      reset(Fault::Timeout); assert(!probe()); fault=f;
      assert(!ufs_test_restart_queue([]{}) && ufs_test_poisoned() && !gHost.ready);
    }
    // Without a fault it is an ordinary restart.
    reset(); assert(!probe() && ufs_test_restart_queue([]{}) && !ufs_test_poisoned() && ufs_test_nop()==0);
  }
  // Pipelined reads (caihong DirectUfsData): runs of one caller in flight on several slots, issued before any is awaited.
  {
    reset();
    std::array<uint8_t,3*131072> runsOut; runsOut.fill(0);
    UfsReadRun runs[3]={{1,32,runsOut.data()},{33,32,runsOut.data()+131072},{65,32,runsOut.data()+2*131072}};
    const uint64_t staged=gStagedCommands;
    assert(ufs_test_read_runs(0,runs,3)==0 && gStagedCommands-staged==3);
    for (unsigned k=0;k<3;++k)   // each run came from its own slot's data area: all three were out together
      assert(std::all_of(runsOut.begin()+k*131072,runsOut.begin()+(k+1)*131072,[k](uint8_t x){return x==uint8_t(0x7b+k);}));
    assert(ufs_test_free_slots()==kPool);   // every slot given back
    // Only one slot free: the first run takes it, the others do not wait for slots this caller holds and are read on their own.
    reset(); runsOut.fill(0);
    std::vector<int> held; while (__builtin_popcount(ufs_test_free_slots())>1) held.push_back(ufs_test_slot_take());
    const unsigned freeSlot=unsigned(__builtin_ctz(ufs_test_free_slots()));
    assert(ufs_test_read_runs(0,runs,3)==0);
    assert(std::all_of(runsOut.begin(),runsOut.end(),[freeSlot](uint8_t x){return x==uint8_t(0x7b+freeSlot);}));
    for (int h: held) ufs_test_slot_give(unsigned(h));
    assert(ufs_test_free_slots()==kPool);
    // A run too large for one staged command, and a run answered BUSY once, are read again on their own with hostRead4k's retries.
    reset(Fault::Busy); busyLeft=1; runsOut.fill(0);
    UfsReadRun busy[2]={{1,32,runsOut.data()},{33,32,runsOut.data()+131072}};
    assert(ufs_test_read_runs(0,busy,2)==0 && busyLeft==0);
    assert(runsOut[0]!=0 && runsOut[131072]!=0 && ufs_test_free_slots()==kPool);
    reset(); std::vector<uint8_t> big(2*131072,0);
    UfsReadRun large[1]={{1,64,big.data()}};
    assert(ufs_test_read_runs(0,large,1)==0 && std::all_of(big.begin(),big.end(),[](uint8_t x){return x==0x7b;}));
    // Bad runs are refused before anything is issued; a quarantined host fails them.
    reset(); auto before=writes;
    UfsReadRun bad[1]={{0xffffffffULL,2,runsOut.data()}};
    assert(ufs_test_read_runs(0,bad,1)==kIOReturnBadArgument && writes==before);
    reset(Fault::Fatal);
    assert(ufs_test_read_runs(0,runs,3)!=0 && ufs_test_poisoned());
  }
  puts("PASS: command slots: per-slot entry, descriptor, tag and data; pool; busy and task-set-full retries; panic slot; one-slot fallback");
  puts("PASS: actual command/queue path; malformed DMA responses, bounds, short reads, sense, quarantine, queue refusal and full-width DMA;"
       " RPMB descriptors, frames, unit attention and busy retries, whose failures never quarantine the host but a fatal status"
       " quarantines it at the next root command");
}
