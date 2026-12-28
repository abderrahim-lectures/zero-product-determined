// Independent C++ verification using packed before-count SameBlock keys.
#define main supported_hub_verifier_unused_main
#include "verify_supported_obstruction.cpp"
#undef main
#include <deque>

static std::vector<int> bfs_component(int root,const std::set<int>& vertices,
        const std::map<int,std::set<int>>& adj){
    std::set<int> seen{root};std::deque<int> q{root};
    while(!q.empty()){
        int u=q.front();q.pop_front();auto it=adj.find(u);
        if(it==adj.end())continue;
        for(int v:it->second){
            if(vertices.count(v)&&!seen.count(v)){seen.insert(v);q.push_back(v);}
        }
    }
    return std::vector<int>(seen.begin(),seen.end());
}

int main(){
    const Word base{8,5,6,2,7,4,1,3,0,9};
    const std::vector<Term> terms={
        {{1,4,6,8},{5,3,4,6,9,0,2,8,1,7}},
        {{0,2,4,7},base},{{0,2,4,8},base},{{0,2,5,7},base},{{0,2,5,8},base},
    };
    std::map<Word,int> alpha;
    for(const auto&t:terms)for(const auto&[w,a]:cube(t))alpha[w]^=a;
    for(auto it=alpha.begin();it!=alpha.end();)if(!it->second)it=alpha.erase(it);else ++it;
    if(alpha.size()!=32){std::printf("FAIL support=%zu\n",alpha.size());return 1;}
    std::set<int> det4,det5,min5;int lower=0;
    std::vector<bool> all_det(1<<10,false);
    for(int u=0;u<(1<<10);++u){
        int card=__builtin_popcount((unsigned)u);bool det=detected(alpha,u);
        all_det[u]=det;
        if(card<4&&det)++lower;
        if(card==4&&det)det4.insert(u);
        if(card==5&&det)det5.insert(u);
    }
    for(int u:det5){bool minimal=true;for(int v:det4)if((v&u)==v){minimal=false;break;}if(minimal)min5.insert(u);}
    const int A=mask_of({0,1,2,3}),C=mask_of({0,4,5,6}),E=mask_of({0,2,4,8});
    if(lower||det4.size()!=52||det5.size()!=148||!min5.empty()||!det4.count(A)||!det4.count(C)||!det4.count(E)){
        std::printf("FAIL detection census\n");return 1;}
    std::set<int> minimal=det4;minimal.insert(min5.begin(),min5.end());
    std::set<int> minimal_all;
    for(int u=0;u<(1<<10);++u)if(all_det[u]){
        bool is_minimal=true;
        for(int v=0;v<(1<<10);++v){
            if(v!=u&&(v&u)==v&&all_det[v]){is_minimal=false;break;}
        }
        if(is_minimal)minimal_all.insert(u);
    }
    if(minimal!=minimal_all){
        std::printf("FAIL higher-cardinality minimal set: direct=%zu ranks45=%zu\n",minimal_all.size(),minimal.size());
        for(int u:minimal_all)if(!minimal.count(u)){std::printf("extra=%d card=%d\n",u,__builtin_popcount((unsigned)u));}
        return 1;
    }
    std::map<int,std::set<Word>> attachment;
    for(int u:minimal)for(const auto&[w,a]:alpha)if(attached(w,u))attachment[u].insert(w);
    std::map<int,std::set<int>> supported_adj,short_adj;
    for(int u:minimal)for(int v:minimal)if(u!=v){
        bool share=false;for(const Word&w:attachment[u])if(attached(w,v)){share=true;break;}
        if(share)supported_adj[u].insert(v);
        if(!(u&v)||__builtin_popcount((unsigned)(u|v))<=6)short_adj[u].insert(v);
    }
    auto acomp=bfs_component(A,minimal,supported_adj),ccomp=bfs_component(C,minimal,supported_adj),
         ecomp=bfs_component(E,minimal,supported_adj),shortcomp=bfs_component(A,minimal,short_adj);
    bool pass=acomp.size()==50&&ccomp.size()==1&&ecomp.size()==1&&shortcomp.size()==52&&
        attachment[C].empty()&&attachment[E].empty()&&__builtin_popcount((unsigned)(A&C))==1;
    if(!pass){std::printf("FAIL components A=%zu C=%zu E=%zu short=%zu\n",acomp.size(),ccomp.size(),ecomp.size(),shortcomp.size());return 1;}
    std::printf("PASS exact F2 packed-key verifier\n");
    std::printf("support=32 det4=52 det5=148 min5=0 lower_detected=0\n");
    std::printf("supported_component_sizes=[50,1,1], short_component_sizes=[52]\n");
    std::printf("unattached C=");print_set(C);std::printf(" and E=");print_set(E);std::printf("\n");
    std::printf("CONCLUSION ShortConnected holds and SupportedMinimalConnected fails.\n");
    std::printf("LIMITATION source-only; no residual ABCD geometry or PartitionProp pair claimed.\n");
    return 0;
}
