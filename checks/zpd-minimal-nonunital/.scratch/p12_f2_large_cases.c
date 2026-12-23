#include <stdio.h>
#include <stdint.h>
int main(void){
long total_found=0;
{
  uint32_t Wout[9]={0,0,0,0,0,0,0,0,0};
  uint32_t coeff[9]={1,2,4,8,16,0,17,30,4};
  uint32_t bas[20]={1u,2u,4u,8u,16u,32u,64u,128u,256u,512u,1024u,2048u,4096u,8192u,16384u,32768u,65536u,131072u,262144u,524288u};
  int found=0; uint32_t N=1u<<20;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<20;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 0 (ridx 0, wmask 0, nullity 20): found=%d |",found);
}
{
  uint32_t Wout[9]={0,0,0,0,0,0,0,0,0};
  uint32_t coeff[9]={1,2,4,8,16,13,16,28,26};
  uint32_t bas[20]={1u,2u,4u,8u,16u,32u,64u,128u,256u,512u,1024u,2048u,4096u,8192u,16384u,32768u,65536u,131072u,262144u,524288u};
  int found=0; uint32_t N=1u<<20;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<20;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 1 (ridx 1, wmask 0, nullity 20): found=%d |",found);
}
{
  uint32_t Wout[9]={5,5,5,5,5,5,5,5,5};
  uint32_t coeff[9]={1,2,4,8,16,13,16,28,26};
  uint32_t bas[12]={4097u,8194u,16388u,32776u,4112u,8224u,16448u,32896u,69888u,139776u,279552u,559104u};
  int found=0; uint32_t N=1u<<12;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<12;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 2 (ridx 1, wmask 23405, nullity 12): found=%d |",found);
}
{
  uint32_t Wout[9]={0,0,0,0,0,0,0,0,0};
  uint32_t coeff[9]={1,1,2,4,8,16,5,9,31};
  uint32_t bas[20]={1u,2u,4u,8u,16u,32u,64u,128u,256u,512u,1024u,2048u,4096u,8192u,16384u,32768u,65536u,131072u,262144u,524288u};
  int found=0; uint32_t N=1u<<20;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<20;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 3 (ridx 2, wmask 0, nullity 20): found=%d |",found);
}
{
  uint32_t Wout[9]={0,0,0,0,0,0,0,0,0};
  uint32_t coeff[9]={1,2,4,8,16,2,31,14,3};
  uint32_t bas[20]={1u,2u,4u,8u,16u,32u,64u,128u,256u,512u,1024u,2048u,4096u,8192u,16384u,32768u,65536u,131072u,262144u,524288u};
  int found=0; uint32_t N=1u<<20;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<20;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 4 (ridx 3, wmask 0, nullity 20): found=%d |",found);
}
{
  uint32_t Wout[9]={0,0,0,0,0,0,0,0,0};
  uint32_t coeff[9]={1,2,4,8,0,8,16,15,18};
  uint32_t bas[20]={1u,2u,4u,8u,16u,32u,64u,128u,256u,512u,1024u,2048u,4096u,8192u,16384u,32768u,65536u,131072u,262144u,524288u};
  int found=0; uint32_t N=1u<<20;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<20;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 5 (ridx 4, wmask 0, nullity 20): found=%d |",found);
}
{
  uint32_t Wout[9]={2,0,2,0,0,0,2,0,2};
  uint32_t coeff[9]={1,2,4,8,0,8,16,15,18};
  uint32_t bas[12]={257u,514u,1028u,2056u,4368u,8736u,17472u,34944u,65536u,131072u,262144u,524288u};
  int found=0; uint32_t N=1u<<12;
  for(uint32_t mask=0; mask<N; ++mask){ uint32_t sol=0; for(int t=0;t<12;t++) if((mask>>t)&1u) sol^=bas[t];
    uint32_t outs[9]; for(int p=0;p<9;p++){ uint32_t m=coeff[p], vp=0; for(int q=0;q<5;q++) if((m>>q)&1u) vp ^= (sol>>(4*q))&15u; outs[p]=Wout[p] | (vp<<3); }
    uint32_t piv[8]={0}; int rk=0; for(int p=0;p<9;p++){ uint32_t x=outs[p]; while(x){ int b=31-__builtin_clz(x); if(piv[b]) x^=piv[b]; else {piv[b]=x; rk++; break;} } }
    if(rk==5){ found=1; total_found++; break; } }
  printf("large case 6 (ridx 4, wmask 8322, nullity 12): found=%d |",found);
}
printf("TOTAL_LARGE_FOUND %ld |",total_found); return total_found?1:0;}