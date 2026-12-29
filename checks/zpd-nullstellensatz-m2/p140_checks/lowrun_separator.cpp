// Exact strengthening of P138's parity-separator search.
// For every one of the 15 adjacent four-edge matchings and every word whose
// five left-label gaps are even, some one of the 16 orientations simultaneously
// (i) has run-cover bound below 7 on the four left labels and (ii) shares an
// independent four-set with that word.  Path independence of Q in both words
// gives the common position cover Q^c of cardinal 6.  This is finite geometric
// evidence, not a Lean proof or a PartitionProp counterexample.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Mask {
  array<uint64_t,4> x{};
  Mask& operator&=(const Mask&o){for(int i=0;i<4;i++)x[i]&=o.x[i];return *this;}
  Mask& operator|=(const Mask&o){for(int i=0;i<4;i++)x[i]|=o.x[i];return *this;}
  Mask operator~()const{Mask r;for(int i=0;i<4;i++)r.x[i]=~x[i];return r;}
  bool any()const{return x[0]||x[1]||x[2]||x[3];}
};
Mask operator&(Mask a,const Mask&b){return a&=b;}
struct Matching { array<int,4> e; array<int,4> c; };
Mask indepMask(const array<int,10>& w, const array<array<Mask,10>,10>& contains,
    const vector<array<int,4>>& qs, const array<int,4>& C) {
  Mask m;for(int i=0;i<3;i++)m.x[i]=~0ULL;m.x[3]=(1ULL<<18)-1;
  for(int i=0;i<9;i++)m &= ~contains[w[i]][w[i+1]];
  return m;
}
array<int,5> gaps(const array<int,10>& w, const array<int,4>& C) {
  int pos[10];for(int i=0;i<10;i++)pos[w[i]]=i;
  int p[4];for(int k=0;k<4;k++)p[k]=pos[C[k]];
  sort(p,p+4);
  return {p[0],p[1]-p[0]-1,p[2]-p[1]-1,p[3]-p[2]-1,9-p[3]};
}
bool evenGaps(const array<int,10>& w, const array<int,4>& C) {
  auto g=gaps(w,C);for(int x:g)if(x%2)return false;return true;
}
int runBound(const array<int,10>& w, const array<int,4>& C) {
  auto g=gaps(w,C);int b=4;for(int x:g)b+=x/2;return b;
}
int main(){
  vector<array<int,4>> qs;
  for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)for(int c=b+1;c<10;c++)for(int d=c+1;d<10;d++)qs.push_back({a,b,c,d});
  array<array<Mask,10>,10> contains{};
  for(int q=0;q<210;q++)for(int k=0;k<4;k++)for(int l=k+1;l<4;l++){
    int a=qs[q][k],b=qs[q][l];contains[a][b].x[q/64]|=1ULL<<(q%64);contains[b][a].x[q/64]|=1ULL<<(q%64);
  }
  vector<Matching> ms;
  for(int a=0;a<9;a++)for(int b=a+2;b<9;b++)for(int c=b+2;c<9;c++)for(int d=c+2;d<9;d++)ms.push_back({{a,b,c,d},{a,b,c,d}});
  vector<array<Mask,16>> cube(ms.size());
  vector<array<int,16>> bounds(ms.size());
  for(int j=0;j<(int)ms.size();j++)for(int bits=0;bits<16;bits++){
    array<int,10> w;iota(w.begin(),w.end(),0);
    for(int k=0;k<4;k++)if(bits&(1<<k)){int i=ms[j].e[k];swap(w[i],w[i+1]);}
    cube[j][bits]=indepMask(w,contains,qs,ms[j].c);bounds[j][bits]=runBound(w,ms[j].c);
  }
  array<int,10> tau;iota(tau.begin(),tau.end(),0);uint64_t total=0,eligible=0,lowSuccess=0;
  do {
    for(int j=0;j<(int)ms.size();j++)if(evenGaps(tau,ms[j].c)){
      auto M=indepMask(tau,contains,qs,ms[j].c);
      eligible++;Mask possible,possibleLow;
      for(int bits=0;bits<16;bits++){
        possible|=cube[j][bits];if(bounds[j][bits]<7)possibleLow|=cube[j][bits];
      }
      if((possibleLow&M).any())lowSuccess++;
      else {
        cerr<<"LOW-RUN COUNTEREXAMPLE matching "<<j<<" edges";for(int e:ms[j].e)cerr<<" "<<e;
        cerr<<" tau";for(int x:tau)cerr<<" "<<x;cerr<<"\n";
        cerr<<"orientation bounds:";for(int b:bounds[j])cerr<<" "<<b;cerr<<"\n";
        return 3;
      }
    }
    total++;
  } while(next_permutation(tau.begin(),tau.end()));
  cout<<"LOW-RUN SEPARATOR OK permutations="<<total<<" eligible="<<eligible<<" lowSuccess="<<lowSuccess<<"\n";
}
