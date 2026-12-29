#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int q=4,t=3,n=8;
vector<array<int,3>> matchings;
vector<int> coverSets;
array<int,3> curM;
bool usedLabels[16];
void recWithStart(int a,int left){
 if(left==0){matchings.push_back(curM);return;}
 if(a>=n)return;
 if(usedLabels[a]){recWithStart(a+1,left);return;}
 if(n-a<2*left)return;
 recWithStart(a+1,left);
 usedLabels[a]=true;
 for(int b=a+1;b<n;b++)if(!usedLabels[b]){
  usedLabels[b]=true;curM[t-left]=(1<<a)|(1<<b);
  recWithStart(a+1,left-1);usedLabels[b]=false;
 }
 usedLabels[a]=false;
}
void rec(int left){recWithStart(0,left);}
bool covers(const array<int,3>&m,int S){
 for(int e:m)if(!(S&e))return false;return true;
}
string pm(const array<int,3>&m){string s="";for(int e:m){s+="{";bool f=true;for(int i=0;i<n;i++)if(e>>i&1){if(!f)s+=",";s+=to_string(i);f=false;}s+="}";}return s;}
int main(){
 rec(t);int M=matchings.size();cerr<<"matchings="<<M<<"\n";
 for(int S=0;S<(1<<n);S++)if(__builtin_popcount((unsigned)S)==q)coverSets.push_back(S);
 int Q=coverSets.size();
 long long triples=0,withCommon=0,pairFailure=0,graphFailure=0,internalFailure=0,hist[4]={};
 array<array<int,3>,3> example{};int exA=-1,exB=-1,exC=-1,pfa=-1,pfb=-1,pfc=-1;
 for(int a=0;a<M;a++)for(int b=a+1;b<M;b++)for(int c=b+1;c<M;c++){
  triples++;bool common=false;for(int j=0;j<Q;j++)if(covers(matchings[a],coverSets[j])&&covers(matchings[b],coverSets[j])&&covers(matchings[c],coverSets[j])){common=true;break;}
  if(!common)continue;withCommon++;
  bool fail=false;int nfailPairs=0;
  const int aa[3]={a,b,c};
  for(int x=0;x<3;x++)for(int y=x+1;y<3;y++){
   int z=3-x-y;bool priv=false;
   for(int j=0;j<Q;j++)if(covers(matchings[aa[x]],coverSets[j])&&covers(matchings[aa[y]],coverSets[j])&&!covers(matchings[aa[z]],coverSets[j])){priv=true;break;}
   if(!priv){fail=true;nfailPairs++;}
  }
  hist[nfailPairs]++;if(fail){
   pairFailure++;if(pfa<0){pfa=a;pfb=b;pfc=c;}
   // Hard cases only: delete every common triple cover and traverse the
   // certainly-detected graph. Other triples have a pair-private link.
   bool vertex[70]; int nv=0;
   for(int j=0;j<Q;j++){
    int cnt=covers(matchings[a],coverSets[j])+covers(matchings[b],coverSets[j])+covers(matchings[c],coverSets[j]);
    vertex[j]=(cnt==1||cnt==2); if(vertex[j])nv++;
   }
   int comp=0; bool seen[70]={};
   for(int j=0;j<Q;j++)if(vertex[j]&&!seen[j]){
    comp++; int stack[70],sp=0;stack[sp++]=j;seen[j]=true;
    while(sp){int x=stack[--sp];for(int y=0;y<Q;y++)if(vertex[y]&&!seen[y]&&__builtin_popcount((unsigned)(coverSets[x]|coverSets[y]))<=q+1){seen[y]=true;stack[sp++]=y;}}
   }
   // Each one-matching subgraph after deleting all triple covers.
  for(int z=0;z<3;z++){
   bool inseen[70]={};int inn=0,inc=0;
   for(int root=0;root<Q;root++)if(vertex[root]&&covers(matchings[aa[z]],coverSets[root])&&!inseen[root]){
    inn++;inc++;int st[70],sp=0;st[sp++]=root;inseen[root]=true;
    while(sp){int x=st[--sp];for(int y=0;y<Q;y++)if(vertex[y]&&covers(matchings[aa[z]],coverSets[y])&&!inseen[y]&&__builtin_popcount((unsigned)(coverSets[x]|coverSets[y]))<=q+1){inseen[y]=true;st[sp++]=y;}}
   }
   if(inc>1){internalFailure++;break;}
  }
  if(nv==0||comp>1){graphFailure++;if(exA<0){exA=a;exB=b;exC=c;}cerr<<"graph failure nv="<<nv<<" comp="<<comp<<" ids="<<a<<","<<b<<","<<c<<"\n";}
  }
 }
 cout<<"q="<<q<<" t="<<t<<" matchings="<<M<<" triples="<<triples<<" withCommon="<<withCommon<<" pairPrivateFailures="<<pairFailure<<" graphFailures="<<graphFailure<<" internalFailures="<<internalFailure<<" hist="<<hist[0]<<","<<hist[1]<<","<<hist[2]<<","<<hist[3]<<"\n";
 if(pfa>=0)cout<<"pair failure example\n"<<pm(matchings[pfa])<<"\n"<<pm(matchings[pfb])<<"\n"<<pm(matchings[pfc])<<"\n";
 if(exA>=0)cout<<"example\n"<<pm(matchings[exA])<<"\n"<<pm(matchings[exB])<<"\n"<<pm(matchings[exC])<<"\n";
}
