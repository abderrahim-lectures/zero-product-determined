#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
struct Rec { int mask, card, cls, kind; }; // kind 0 complement, 1 minimal4, 2 minimal5
vector<int> masksWithCard(int card){
  vector<int> out;
  for(int m=0;m<1024;m++)if(__builtin_popcount((unsigned)m)==card)out.push_back(m);
  return out;
}
string nameMask(int m){string s="{";bool first=true;for(int i=0;i<10;i++)if(m>>i&1){if(!first)s+=",";first=false;s+=to_string(i);}return s+"}";}
int costWord(const array<int,10>&w,int mask,int card){
  int run=0,extra=0;
  for(int x:w){if(mask>>x&1){extra+=run/2;run=0;}else run++;}
  return card+extra+run/2;
}
bool goodFour(const Rec& self,const vector<Rec>& rs,array<int,10>& witness){
  array<int,10>w; iota(w.begin(),w.end(),0);
  do {
    bool ok=true;
    for(auto&r:rs){int c=costWord(w,r.mask,r.card);if(r.cls==self.cls){if(r.mask==self.mask&&c>=7)ok=false;}else if(c<7)ok=false;if(!ok)break;}
    if(ok){witness=w;return true;}
  } while(next_permutation(w.begin(),w.end()));
  return false;
}
bool goodFive(const Rec& self,const vector<Rec>& rs,array<int,10>&witness){
  vector<int>a,b;for(int x=0;x<10;x++)((self.mask>>x&1)?a:b).push_back(x);
  array<int,10>w{};
  do {
    do {
      for(int parity=0;parity<2;parity++){
        for(int i=0;i<5;i++){w[2*i+parity]=a[i];w[2*i+1-parity]=b[i];}
        bool ok=true;
        for(auto&r:rs)if(r.cls!=self.cls&&costWord(w,r.mask,r.card)<7){ok=false;break;}
        if(ok){witness=w;return true;}
      }
    } while(next_permutation(b.begin(),b.end()));
  } while(next_permutation(a.begin(),a.end()));
  return false;
}
int main(){
  int A=(1<<0)|(1<<1)|(1<<2)|(1<<3), C=(1<<0)|(1<<4)|(1<<5)|(1<<6);
  int B=(1<<4)|(1<<5)|(1<<7)|(1<<8)|(1<<9),D=(1<<1)|(1<<2)|(1<<7)|(1<<8)|(1<<9);
  auto FOUR=masksWithCard(4),FIVE=masksWithCard(5);
  long long total=0,fail=0;int failedCases=0;
  for(int E:FOUR){
    if(__builtin_popcount((unsigned)(A&E))!=1||__builtin_popcount((unsigned)(C&E))!=1||__builtin_popcount((unsigned)(E&B))!=2||__builtin_popcount((unsigned)(E&D))!=2)continue;
    vector<int> hs;
    for(int H:FIVE)if((H&E)==0&&__builtin_popcount((unsigned)(H&A))==2&&__builtin_popcount((unsigned)(H&C))==2&&__builtin_popcount((unsigned)(H&B))<=3&&__builtin_popcount((unsigned)(H&D))<=3)hs.push_back(H);
    if(hs.size()!=1){cerr<<"bad H\n";return 2;}int H=hs[0];
    for(int cs=0;cs<3;cs++)for(int T:FIVE){
      if(__builtin_popcount((unsigned)(A&T))!=2||__builtin_popcount((unsigned)(B&T))>3)continue;
      bool ok;
      if(cs==0)ok=__builtin_popcount((unsigned)(E&T))==2&&__builtin_popcount((unsigned)(H&T))<=3;
      else if(cs==1)ok=__builtin_popcount((unsigned)(C&T))==2&&__builtin_popcount((unsigned)(D&T))<=3;
      else ok=__builtin_popcount((unsigned)(C&T))==2&&__builtin_popcount((unsigned)(D&T))<=3&&__builtin_popcount((unsigned)(E&T))==2&&__builtin_popcount((unsigned)(H&T))<=3;
      if(!ok)continue;
      total++;
      // scalar ids: A/B zero, C/D lambda, E/H nu, T mu; merge according to case.
      int cm=cs==0?1:(cs==1?2:3);
      vector<Rec> rs={{A,4,0,1},{B,5,0,2},{1023^B,5,0,0},{C,4,1,1},{D,5,1,2},{1023^D,5,1,0},{E,4,2,1},{H,5,2,2},{1023^H,5,2,0},{T,5,cm,2},{1023^T,5,cm,0}};
      bool configFail=false;
      for(auto&r:rs)if(r.kind){
        array<int,10>w{};bool good=r.kind==1?goodFour(r,rs,w):goodFive(r,rs,w);
        if(!good){
          if(!configFail){fail++;failedCases++;configFail=true;}
          cout<<"FAIL case="<<cs<<" E="<<nameMask(E)<<" H="<<nameMask(H)<<" T="<<nameMask(T)<<" set="<<nameMask(r.mask)<<" kind="<<r.kind<<"\n";
        }
      }
    }
  }
  cout<<"RUN-SURVIVOR CHECK total="<<total<<" failedConfigurations="<<failedCases<<" failedSetWitnesses="<<fail<<"\n";
}
