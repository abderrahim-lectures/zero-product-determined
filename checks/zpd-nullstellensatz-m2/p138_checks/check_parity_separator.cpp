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
Mask indepMask(const array<int,10>& w, const array<array<Mask,10>,10>& contains) {
  Mask m;for(int i=0;i<3;i++)m.x[i]=~0ULL;m.x[3]=(1ULL<<18)-1;
  for(int i=0;i<9;i++)m &= ~contains[w[i]][w[i+1]];
  return m;
}
bool evenGaps(const array<int,10>& w, const array<int,4>& C) {
  int pos[10];for(int i=0;i<10;i++)pos[w[i]]=i;
  int p[4];for(int k=0;k<4;k++)p[k]=pos[C[k]];
  sort(p,p+4);
  if(p[0]%2 || (9-p[3])%2)return false;
  for(int k=0;k<3;k++)if((p[k+1]-p[k])%2!=1)return false;
  return true;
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
  cerr<<"matchings="<<ms.size()<<" Q="<<qs.size()<<"\n";
  vector<array<Mask,16>> cube(ms.size());
  for(int j=0;j<(int)ms.size();j++)for(int bits=0;bits<16;bits++){
    array<int,10> w;iota(w.begin(),w.end(),0);
    for(int k=0;k<4;k++)if(bits&(1<<k)){int i=ms[j].e[k];swap(w[i],w[i+1]);}
    cube[j][bits]=indepMask(w,contains);
  }
  // Regression: the unflipped base orientation fails on this eligible word,
  // while the union of all sixteen orientations succeeds.
  array<int,10> regression{4,6,3,5,0,2,1,8,7,9};
  auto regressionMask=indepMask(regression,contains);
  if(!evenGaps(regression,ms[0].c) || (regressionMask&cube[0][0]).any()){
    cerr<<"REGRESSION FAILURE: fixed-base obstruction not found\n";return 3;
  }
  Mask regressionPossible;for(int bits=0;bits<16;bits++)regressionPossible|=cube[0][bits];
  if(!(regressionMask&regressionPossible).any()){
    cerr<<"REGRESSION FAILURE: no orientation succeeds\n";return 4;
  }
  array<int,10> tau;iota(tau.begin(),tau.end(),0);uint64_t total=0,eligible=0;
  do {
    auto M=indepMask(tau,contains);
    for(int j=0;j<(int)ms.size();j++)if(evenGaps(tau,ms[j].c)){
      eligible++;Mask possible;for(int bits=0;bits<16;bits++)possible|=cube[j][bits];
      if(!(possible&M).any()){
        cerr<<"COUNTEREXAMPLE matching "<<j<<" edges";for(int e:ms[j].e)cerr<<" "<<e;
        cerr<<" tau";for(int x:tau)cerr<<" "<<x;cerr<<"\n";return 2;
      }
    }
    total++;
  } while(next_permutation(tau.begin(),tau.end()));
  cout<<"EXHAUSTIVE OK permutations="<<total<<" eligible="<<eligible<<"\n";
  cout<<"REGRESSION OK: base orientation fails; some depth-four orientation succeeds\n";
}
