#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
int q=5,t=4,n=10,Q=0,M=0;
vector<vector<int>> matchings;
vector<int> coverSets;
vector<int> curM; bool usedLabels[32];
void recWithStart(int a,int left){
 if(left==0){matchings.push_back(curM);return;}
 if(a>=n)return;
 if(usedLabels[a]){recWithStart(a+1,left);return;}
 if(n-a<2*left)return;
 // Leave `a` unmatched, or pair the first selected label with one partner.
 recWithStart(a+1,left);
 usedLabels[a]=true;
 for(int b=a+1;b<n;b++)if(!usedLabels[b]){
  usedLabels[b]=true;curM[t-left]=(1<<a)|(1<<b);
  recWithStart(a+1,left-1);usedLabels[b]=false;
 }
 usedLabels[a]=false;
}
void rec(int left){recWithStart(0,left);}
inline bool covers(const vector<int>&m,int S){for(int e:m)if(!(S&e))return false;return true;}
string pm(const vector<int>&m){string s="";for(int e:m){s+="{";bool f=true;for(int i=0;i<n;i++)if(e>>i&1){if(!f)s+=",";s+=to_string(i);f=false;}s+="}";}return s;}
int main(int argc,char**argv){
 if(argc>1)q=atoi(argv[1]);if(argc>2)t=atoi(argv[2]);n=2*q;curM.resize(t);long long trials=argc>3?atoll(argv[3]):10000;
 rec(t);M=matchings.size();for(int S=0;S<(1<<n);S++)if(__builtin_popcount((unsigned)S)==q)coverSets.push_back(S);Q=coverSets.size();
 vector<vector<uint64_t>> adj(Q,vector<uint64_t>((Q+63)/64));
 for(int i=0;i<Q;i++)for(int j=0;j<Q;j++)if(__builtin_popcount((unsigned)(coverSets[i]|coverSets[j]))<=q+1)adj[i][j/64]|=1ULL<<(j%64);
 mt19937_64 rng(1442026);long long common=0,fail=0;int ea=-1,eb=-1,ec=-1,en=0,ecomp=0;
 for(long long z=0;z<trials;z++){
  int a=rng()%M,b=rng()%M,c=rng()%M;if(a==b||a==c||b==c){z--;continue;}
  const int ids[3]={a,b,c};bool hasCommon=false;for(int j=0;j<Q;j++)if(covers(matchings[a],coverSets[j])&&covers(matchings[b],coverSets[j])&&covers(matchings[c],coverSets[j])){hasCommon=true;break;}
  if(!hasCommon)continue;common++;
  vector<uint64_t> alive((Q+63)/64),seen((Q+63)/64);int nv=0;
  for(int j=0;j<Q;j++){int cnt=covers(matchings[a],coverSets[j])+covers(matchings[b],coverSets[j])+covers(matchings[c],coverSets[j]);if(cnt==1||cnt==2){alive[j/64]|=1ULL<<(j%64);nv++;}}
  int comp=0;
  for(int root=0;root<Q;root++)if((alive[root/64]>>(root%64)&1)&&!(seen[root/64]>>(root%64)&1)){
   comp++;vector<int> st={root};seen[root/64]|=1ULL<<(root%64);
   while(!st.empty()){int x=st.back();st.pop_back();for(int y=0;y<Q;y++)if((alive[y/64]>>(y%64)&1)&&!(seen[y/64]>>(y%64)&1)&&(adj[x][y/64]>>(y%64)&1)){seen[y/64]|=1ULL<<(y%64);st.push_back(y);}}
  }
  if(nv==0||comp>1){fail++;if(ea<0){ea=a;eb=b;ec=c;en=nv;ecomp=comp;}if(fail<=5)cerr<<"FAIL nv="<<nv<<" comp="<<comp<<" ids="<<a<<","<<b<<","<<c<<"\n";}
 }
 cout<<"q="<<q<<" t="<<t<<" M="<<M<<" Q="<<Q<<" trials="<<trials<<" common="<<common<<" graphFailures="<<fail<<"\n";
 if(ea>=0)cout<<"example nv="<<en<<" comp="<<ecomp<<"\n"<<pm(matchings[ea])<<"\n"<<pm(matchings[eb])<<"\n"<<pm(matchings[ec])<<"\n";
}
