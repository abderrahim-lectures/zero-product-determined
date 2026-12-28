// Standalone exact F2 verifier for the four-cube supported-hub obstruction.
// No project scripts or nonstandard libraries are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <map>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>

using Word = std::array<int,10>;
struct Term { std::vector<int> edges; Word base; };

static Word apply_swap(Word w,int e){std::swap(w[e],w[e+1]);return w;}
static int mask_of(std::initializer_list<int> xs){int u=0;for(int x:xs)u|=1<<x;return u;}
static std::vector<int> labels(int u){std::vector<int> v;for(int x=0;x<10;++x)if((u>>x)&1)v.push_back(x);return v;}
static void print_set(int u){std::printf("{");bool first=true;for(int x:labels(u)){if(!first)std::printf(",");first=false;std::printf("%d",x);}std::printf("}");}
/* Word printing is unnecessary: the certificate is checked, not merely displayed. */

static std::map<Word,int> cube(const Term& t){
    std::map<Word,int> out;
    for(int bits=0;bits<(1<<t.edges.size());++bits){
        Word w=t.base;
        for(int j=0;j<(int)t.edges.size();++j)if((bits>>j)&1)w=apply_swap(w,t.edges[j]);
        out[w]^=1; // F2; every sign is 1.
    }
    for(auto it=out.begin();it!=out.end();)if(!it->second)it=out.erase(it);else ++it;
    return out;
}
static std::uint64_t key(int u,const Word&w){
    int pos[10];for(int i=0;i<10;++i)pos[w[i]]=i;
    std::uint64_t k=0;
    for(int j=0;j<10;++j){int before=0;for(int x=0;x<10;++x)if(((u>>x)&1)&&pos[x]<pos[j])++before;k|=(std::uint64_t)before<<(4*j);}
    return k;
}
static bool detected(const std::map<Word,int>& alpha,int u){
    std::unordered_map<std::uint64_t,int> sums;
    for(const auto& [w,a]:alpha)sums[key(u,w)]^=a;
    for(const auto& [k,a]:sums)if(a)return true;
    return false;
}
static int parity_cover(const Word&w,int k){int u=0;for(int i=0;i<5;++i)u|=1<<w[2*i+(i<k?1:0)];return u;}
static bool attached(const Word&w,int u){for(int k=0;k<=5;++k)if((u&parity_cover(w,k))==u)return true;return false;}

int main(){
    const std::vector<Term> terms={
        {{0,2,4,6},{1,0,2,4,3,5,6,8,7,9}},
        {{1,4,6,8},{7,3,6,4,8,2,9,1,5,0}},
        {{0,2,4,6,8},{7,3,6,4,8,2,9,1,5,0}},
        {{0,2,4,6,8},{8,5,6,2,7,4,1,3,0,9}},
    };
    std::map<Word,int> alpha;
    for(const auto&t:terms)for(const auto&[w,a]:cube(t))alpha[w]^=a;
    for(auto it=alpha.begin();it!=alpha.end();)if(!it->second)it=alpha.erase(it);else ++it;
    const int A=mask_of({0,1,2,3}),C=mask_of({0,4,5,6});
    const int B=mask_of({4,5,7,8,9}),D=mask_of({1,2,7,8,9}),R=mask_of({7,8,9});
    if(alpha.size()!=80){std::printf("FAIL support %zu\n",alpha.size());return 1;}
    std::vector<int> det4,det5,min5;
    int lower_nonzero=0;
    for(int u=0;u<(1<<10);++u){
        int card=__builtin_popcount((unsigned)u);bool det=detected(alpha,u);
        if(card<4&&det)++lower_nonzero;
        if(card==4&&det)det4.push_back(u);
        if(card==5&&det)det5.push_back(u);
    }
    for(int u:det5){bool minimal=true;for(int v:det4)if((v&u)==v){minimal=false;break;}if(minimal)min5.push_back(u);}
    auto in=[&](const std::vector<int>&v,int u){return std::find(v.begin(),v.end(),u)!=v.end();};
    bool geometry=in(det4,A)&&in(det4,C)&&in(min5,B)&&in(min5,D)&&
        (A&B)==0&&(C&D)==0&&__builtin_popcount((unsigned)(A&C))==1&&(B&D)==R;
    if(lower_nonzero||!geometry||det4.size()!=31||det5.size()!=141||min5.size()!=29){
        std::printf("FAIL lower=%d geometry=%d det4=%zu det5=%zu min5=%zu\n",lower_nonzero,geometry,det4.size(),det5.size(),min5.size());return 1;
    }
    std::vector<int> minimal=det4;minimal.insert(minimal.end(),min5.begin(),min5.end());
    int hubs=0;
    std::map<int,std::vector<Word>> attach;
    for(int u:minimal)for(const auto&[w,a]:alpha)if(attached(w,u))attach[u].push_back(w);
    for(const auto&[w,a]:alpha)if(attached(w,A)&&attached(w,C))++hubs;
    if(hubs){std::printf("FAIL common hubs %d\n",hubs);return 1;}
    // Shortest supported-cover path A to C; vertices share an attaching support word.
    std::map<int,int> dist,prev;std::deque<int> q;
    dist[A]=0;q.push_back(A);
    while(!q.empty()&&!dist.count(C)){
        int u=q.front();q.pop_front();
        for(int v:minimal)if(!dist.count(v)){
            bool share=false;
            for(const Word&w:attach[u])if(attached(w,v)){share=true;break;}
            if(share){dist[v]=dist[u]+1;prev[v]=u;q.push_back(v);}
        }
    }
    std::printf("PASS exact F2 SameBlock verifier\n");
    std::printf("support=80 det4=31 det5=141 min5=29 lower_detected=0\n");
    std::printf("A=");print_set(A);std::printf(" C=");print_set(C);std::printf(" B=");print_set(B);std::printf(" D=");print_set(D);std::printf("\n");
    std::printf("|A inter C|=1, B inter D=R=");print_set(R);std::printf(", common_supported_hubs=0\n");
    if(dist.count(C)){
        std::printf("shortest_supported_path_edges=%d\n",dist[C]);
        std::vector<int> path{C};while(path.back()!=A)path.push_back(prev[path.back()]);std::reverse(path.begin(),path.end());
        std::printf("path=");for(int u:path){print_set(u);std::printf(" ");}std::printf("\n");
    }else std::printf("no supported path (unexpected; checked only as diagnostic)\n");
    std::printf("LIMITATION source vector only; no PartitionProp partner and no TargetMinimalFourExclusion counterexample claimed.\n");
    return 0;
}
