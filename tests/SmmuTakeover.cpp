// SPDX-License-Identifier: BSD-2-Clause-Patent
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <array>
#include <vector>
#include <utility>
#include "../SmmuTakeover.h"
int main()
{
  std::array<uint32_t,0xd0000/4> r{};
  auto reset=[&] {r.fill(0); r[0x20/4]=0x40000080; r[0x24/4]=0x60000046; r[0x28/4]=0x5111;};
  auto plan=[&] {return planUfsSmmu(0x60,0x8cb5e9000ULL,0x22000,[&](unsigned at){return r.at(at/4);});};
  reset(); auto p=plan(); assert(!p.error && !p.reuse && p.slot==127 && p.bank==69);
  r[(0x800+4*110)/4]=0x80000060; r[(0xc00+4*110)/4]=69;
  r[(0x1000+4*69)/4]=0x10000;
  p=plan(); assert(!p.error && p.reuse && p.slot==110);
  r[(0x800+4*111)/4]=0x80000060; r[(0xc00+4*111)/4]=69; assert(plan().error);
  // Another stream still pointing at the top bank (a mapping left by an earlier run): the plan moves to the next free bank down.
  reset(); r[0x800/4]=0x80000061; r[0xc00/4]=69; p=plan(); assert(!p.error && !p.reuse && p.bank==68 && p.slot==127);
  // The next banks may be held too, or translating: each is skipped; with every attempt blocked the first refusal is reported.
  reset(); r[0x800/4]=0x80000061; r[0xc00/4]=69; r[0x804/4]=0x80000062; r[0xc04/4]=68; r[(128+67)*4096/4]=1; p=plan(); assert(!p.error && p.bank==66);
  reset(); for(unsigned k=0;k<8;++k){r[(0x800+4*k)/4]=0x80000100+k;r[(0xc00+4*k)/4]=69-k;}
  p=plan(); assert(p.error && !__builtin_strcmp(p.error,"reserved context bank already used") && p.bank==69);
  reset(); r[0x800/4]=0x80000060; r[0xc00/4]=1; assert(plan().error);
  // Our stream already mapped to the fallback bank by an earlier run (the top bank held by another stream): reused, not refused.
  reset(); r[0x800/4]=0x80000061; r[0xc00/4]=69; r[0x804/4]=0x80000060; r[0xc04/4]=68; r[(0x1000+4*68)/4]=0x10000;
  p=plan(); assert(!p.error && p.reuse && p.bank==68 && p.slot==1);
  reset(); r[0x800/4]=0x80010060; r[0xc00/4]=69; assert(plan().error);
  reset(); r[0x800/4]=0x80008060; r[0xc00/4]=1; assert(!plan().error); // Distinct 16-bit SID.
  reset(); r[(128+69)*4096/4]=1; p=plan(); assert(!p.error && p.bank==68); // translating top bank: use the next one
  reset(); for(unsigned k=0;k<8;++k) r[(128+69-k)*4096/4]=1; assert(plan().error);
  reset(); r[0x24/4]|=0x80000000; assert(plan().error); // Never guess 64K register geometry.
  reset(); for(unsigned i=0;i<128;++i) {r[(0x800+4*i)/4]=0x80000100+i;r[(0xc00+4*i)/4]=1;}
  assert(plan().error);
  // The reported DMA range fits every 36-bit IDR2 limit, but the previous
  // CBA2R=0 setup faults on its first byte (ARM IHI0062D.c table 3-1).
  reset(); p=plan(); assert(!p.error && p.pages==128);
  auto read=[&](unsigned at){return r.at(at/4);};
  std::vector<std::pair<unsigned,uint32_t>> writes;
  unsigned drop=0xffffffffU;
  auto write=[&](unsigned at,uint32_t value) {
    writes.emplace_back(at,value);
    if(at!=drop) r.at(at/4)=value;
    if(at==0x800+4*p.slot) {
      assert(read(0x1800+4*p.bank)==1);
      assert(read(0x1000+4*p.bank)==0x10000);
      assert(read((p.pages+p.bank)*4096)==0);
    }
  };
  auto configure=[&]{return configureUfsSmmu(p,0x60,read,write);};
  auto inputFault=[&](uint64_t address) {
    // Independent bypass-only architecture rule, not a hardware emulator.
    return !(read(0x1800+4*p.bank)&1) && (address>>32);
  };
  assert(inputFault(0x8cb5e9000ULL));
  assert(!inputFault(0xffffffffULL) && inputFault(0x100000000ULL));
  assert(!configure() && !inputFault(0x8cb5e9000ULL));
  assert(!inputFault(0x8cb60afffULL)); // Final byte of the same allocation.
  assert(writes.size()==5);
  p=plan(); writes.clear(); assert(p.reuse && !configure() && writes.empty());
  r[(0x1800+4*p.bank)/4]=0;
  assert(!configure() && writes.size()==1 && writes[0].first==0x1800+4*p.bank);
  // A refused context-format write must stop before stream publication.
  for(unsigned offset : {0x1800+4*69, 0x1000+4*69, 0xc00+4*127, 0x800+4*127}) {
    reset(); p=plan(); writes.clear(); drop=offset;
    assert(configure());
    if(offset!=0x800+4*127) assert(read(0x800+4*127)==0);
  }
  reset(); p=plan(); r[(128+69)*4096/4]=2; drop=(128+69)*4096;
  assert(configure()); // An ignored disable write cannot publish a stream.
  assert(read(0x800+4*p.slot)==0);
  // Full extent, overflow and each independent hardware address width.
  for(unsigned shift : {0U,4U,8U}) {
    reset(); r[0x28/4] &= ~(15U<<shift); assert(plan().error);
    r[0x28/4] |= 6U<<shift; assert(plan().error); // Reserved width.
  }
  reset();
  for(auto range : {std::pair<uint64_t,uint64_t>{0x8cb5e9000ULL,0},
       {0xfffffffffULL,2}, {0xfffffffffffff000ULL,0x22000}, {0x1000000000ULL,1}})
    assert(planUfsSmmu(0x60,range.first,range.second,read).error);
  assert(!planUfsSmmu(0x60,0xfffffffffULL,1,read).error);
  r[0x28/4]&=~(1U<<12); assert(plan().error);
  reset(); r[0x20/4]&=~(1U<<30); assert(plan().error);
  // Reused context with an unexpected VMID/attribute must not be repaired.
  reset(); p=plan(); drop=0xffffffffU; assert(!configure());
  r[(0x1800+4*p.bank)/4]=0x10001; p=plan(); assert(p.error);
  writes.clear(); assert(configure() && writes.empty());
  {
    uint32_t tcr2 = 0;
    assert(ufsSmmuSupports36BitStage1(0x40000080U, 0x5111U, &tcr2)); // SM8550 IDR2: 36-bit IAS/OAS/UBS
    assert(tcr2 == (1U | (7U << 15)));
    assert(ufsSmmuSupports36BitStage1(0x40000080U, 0x5555U, &tcr2)); // 48-bit clamps OAS to 5
    assert(tcr2 == (5U | (7U << 15)));
    assert(!ufsSmmuSupports36BitStage1(0x40000080U, 0x5110U, &tcr2)); // 32-bit IAS rejected
    assert(!ufsSmmuSupports36BitStage1(0x40000080U, 0x5101U, &tcr2)); // 32-bit OAS rejected
    assert(!ufsSmmuSupports36BitStage1(0x40000080U, 0x5011U, &tcr2)); // 32-bit UBS rejected
    assert(!ufsSmmuSupports36BitStage1(0x00000080U, 0x5111U, &tcr2)); // No S1TS rejected
    assert(!ufsSmmuSupports36BitStage1(0x40000080U, 0x4111U, &tcr2)); // No 4K granule rejected
    uint64_t l1[512];
    const uint64_t tblPa = 0x8c1234000ULL;
    ufsSmmuFillIdentityL1(l1, tblPa);
    assert(l1[0] == (tblPa | 3ULL));                       // Self-referencing L0->L1 table pointer (i564 safe)
    assert(l1[1] == 0);                                    // Below 0x80000000 unmapped
    assert(l1[2] == ((2ULL << 30) | kUfsSmmuBlockWbIs));   // 0x80000000 low bank start
    assert(l1[3] == ((3ULL << 30) | kUfsSmmuBlockWbIs));   // 0xc0000000 low bank
    assert(l1[35] == ((35ULL << 30) | kUfsSmmuBlockWbIs)); // 0x8c0000000 12 GiB high bank
    assert(l1[63] == ((63ULL << 30) | kUfsSmmuBlockWbIs)); // 63..64 GiB top
    assert(l1[64] == 0 && l1[511] == 0);
  }
  // UFS Auto-Hibern8 AHIT encode/decode checks.
  assert(ufsAhitEncodeMs(0) == 0 && ufsAhitDecodeMs(0) == 0);
  assert(ufsAhitEncodeMs(15) == ((3U << 10) | 15U) && ufsAhitDecodeMs(ufsAhitEncodeMs(15)) == 15U);
  assert(ufsAhitEncodeMs(1000) == ((3U << 10) | 1000U) && ufsAhitDecodeMs(ufsAhitEncodeMs(1000)) == 1000U);
  assert(ufsAhitEncodeMs(2500) == ufsAhitEncodeMs(1000));
  assert(ufsAhitDecodeMs((6U << 10) | 10U) == 0);
  // Dedicated Stage-1 bank reservation: startFromTop=1 picks banks-2 and leaves banks-1 free for SmmuBypass.h.
  reset();
  {
    auto p0 = planUfsSmmu(0x60, 0xd0000000ULL, 0x10000, [&](unsigned o) { return r[o/4]; }, 1);
    assert(!p0.error && p0.bank == 68); // banks=70 -> banks-2 = 68; banks-1 = 69 stays untouched for SmmuBypass.h!
    r[(0x800 + 4 * p0.slot) / 4] = 0x80000060U;
    r[(0xc00 + 4 * p0.slot) / 4] = p0.bank;
    auto p1 = planUfsSmmu(0x1401, 0x9c900000ULL, 8ULL << 20, [&](unsigned o) { return r[o/4]; }, 1);
    assert(!p1.error && p1.bank == 67); // Wi-Fi falls through to banks-3 = 67; banks-1 = 69 still untouched!
  }
  // A warm reset can leave our own stream on a bank an earlier run of this driver used. The dedicated search (startFromTop=1) moves the
  // stream, with its queue stopped, instead of refusing to boot; each result must also go through the ordered configuration.
  {
    auto leave=[&](unsigned group,unsigned stream,unsigned bank,uint32_t sctlr) {
      r[(0x800+4*group)/4]=0x80000000U|stream; r[(0xc00+4*group)/4]=bank;
      r[(0x1000+4*bank)/4]=0x10000; r[(0x1800+4*bank)/4]=1; r[(128+bank)*4096/4]=sctlr;
    };
    auto rd=[&](unsigned at){return r.at(at/4);};
    auto dedicated=[&]{return planUfsSmmu(0x60,0x8cb5e9000ULL,0x22000,rd,1);};
    auto settles=[&](unsigned group,unsigned bank) {
      const UfsSmmuPlan m=dedicated();
      if (m.error || m.slot!=group || m.bank!=bank) return false;
      bool ordered=true;
      const char *e=configureUfsSmmu(m,0x60,rd,[&](unsigned at,uint32_t v){
        // The stream reaches the bank only once the bank is a 64-bit bypass.
        if (at==0xc00+4*group) ordered=rd(0x1800+4*bank)==1 && rd(0x1000+4*bank)==0x10000 && rd((128+bank)*4096)==0;
        r.at(at/4)=v;
      });
      return !e && ordered && rd(0x800+4*group)==0x80000060U && rd(0xc00+4*group)==bank && rd((128+bank)*4096)==0;
    };
    reset(); leave(5,0x60,69,0); assert(settles(5,68));        // the top bank, from a run that searched from the top
    assert(rd((128+69)*4096)==0 && rd(0x1000+4*69)==0x10000);  // which is left as it was, for the shared bypass streams
    reset(); leave(5,0x60,69,0); leave(6,0x1c00,69,0); assert(settles(5,68));   // shared with another stream: that one stays
    assert(rd(0xc00+4*6)==69);
    reset(); leave(5,0x60,68,0x61); assert(settles(5,68));     // our own bank with stage 1 still on: reset
    reset(); leave(5,0x60,66,0x61); assert(settles(5,68));     // a lower bank of ours
    reset(); leave(5,0x60,69,0); leave(6,0x61,68,0); assert(settles(5,67));     // the dedicated bank is taken: the next one
    reset(); leave(5,0x60,68,0); assert(dedicated().reuse);    // nothing to move: reused as before
    // Still refused: a bank outside the range this driver hands out (firmware or another OS), a masked or a double mapping.
    reset(); leave(5,0x60,1,0); assert(dedicated().error);
    reset(); leave(5,0x60,69,0); r[(0x800+4*5)/4]|=1U<<16; assert(dedicated().error);
    reset(); leave(5,0x60,69,0); leave(6,0x60,69,0); assert(dedicated().error);
    // A bank of another stream that translates is never reset.
    reset(); leave(5,0x60,69,0); for (unsigned k=0;k<8;++k) leave(10+k,0x100+k,68-k,1); assert(dedicated().error);
    for (unsigned k=0;k<8;++k) assert(rd((128+68-k)*4096)==1);
  }
  puts("PASS: SMMU geometry/conflicts, VA64 high-DMA regression, full-range width limits, ordered configuration, reuse/repair, blocked-write refusal, Stage-1 36-bit WB-IS identity helpers, and UFS AHIT");
}
