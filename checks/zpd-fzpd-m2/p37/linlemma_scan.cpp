#include <bits/stdc++.h>
using namespace std;
int p;
int mod(int x){x%=p; if(x<0)x+=p; return x;}
int invmod(int a){a=mod(a); int e=p-2, r=1; while(e){ if(e&1) r=r*a%p; a=a*a%p; e>>=1;} return r;}
// RREF rows, return rank and put RREF in A (for nullspace)
int rref(vector<vector<int>>& A, vector<int>& piv){
    int n=A.size(); int m=n?A[0].size():0; int r=0; piv.clear();
    for(int c=0;c<m;c++){
        int pw=-1; for(int i=r;i<n;i++) if(mod(A[i][c])){pw=i;break;}
        if(pw<0) continue;
        swap(A[r],A[pw]);
        int iv=invmod(A[r][c]);
        for(int j=0;j<m;j++) A[r][j]=mod(A[r][j]*iv);
        for(int i=0;i<n;i++) if(i!=r && mod(A[i][c])){
            int f=mod(A[i][c]);
            for(int j=0;j<m;j++) A[i][j]=mod(A[i][j]-f*A[r][j]);
        }
        piv.push_back(c); r++;
    }
    return r;
}
vector<vector<int>> nullspace(const vector<vector<int>>& rows,int m){
    vector<vector<int>> A=rows; vector<int> piv; int r=rref(A,piv);
    vector<bool> isp(m,false); for(int c:piv) isp[c]=true;
    vector<vector<int>> ns;
    for(int fc=0;fc<m;fc++) if(!isp[fc]){
        vector<int> v(m,0); v[fc]=1;
        for(int i=0;i<r;i++) v[piv[i]]=mod(-A[i][fc]);
        ns.push_back(v);
    }
    return ns;
}
int dot(const vector<int>&a,const vector<int>&b){long long s=0; for(int i=0;i<(int)a.size();i++) s+=(long long)a[i]*b[i]; return mod(s);}
int rankrows(vector<vector<int>> rows,int m){
    vector<int> piv; return rref(rows,piv);
}
int main(int argc,char**argv){
    p=atoi(argv[1]);
    vector<vector<vector<int>>> K={
      {{1,-1,0,0,0,0},{0,0,0,1,0,-1}},
      {{0,0,-1,1,0,0},{0,-1,0,0,1,0}},
      {{-1,0,1,0,0,0},{0,0,0,0,-1,1}}
    };
    vector<vector<vector<int>>> Kperp;
    for(int s=0;s<3;s++){
        vector<vector<int>> rows=K[s];
        for(auto &v:rows) for(int&x:v) x=mod(x);
        Kperp.push_back(nullspace(rows,6));
        if((int)Kperp[s].size()!=4){ cerr<<"Kperp size error\n"; return 1;}
    }
    long long total=0,bad=0,except=0; vector<vector<int>> exlist;
    vector<int> al(6);
    // enumerate projective lines: first nonzero coordinate =1
    function<void(int,int)> rec=[&](int pos,int started){
        if(pos==6){
            if(!started) return;
            total++;
            vector<vector<int>> cons;
            for(int s=0;s<3;s++){
                vector<vector<int>> M=K[s];
                M.push_back(al);
                for(auto &row:M) for(int&x:row) x=mod(x);
                auto ns=nullspace(M,6); // basis of (F alpha + K_s)^perp
                for(auto &v:ns) cons.push_back(v);
            }
            int r=rankrows(cons,6);
            int dimI=6-r;
            if(dimI!=1){
                bad++;
                int S=0,Cp=0,Cm=0;
                for(int x:al) S=mod(S+x);
                Cp=mod(al[0]+al[3]+al[4]);
                Cm=mod(al[1]+al[2]+al[5]);
                bool ok=false;
                if(S==0 && Cp==0 && Cm==0 && al[1]!=0){
                    int q=mod(-al[0]*invmod(al[1]));
                    if(q!=0 && q!=1){
                        vector<int> pred={mod(-q),1,mod(q-1),1,mod(q-1),mod(-q)};
                        int b=al[1]; bool same=true;
                        for(int i=0;i<6;i++) if(al[i]!=mod(b*pred[i])) same=false;
                        if(same) ok=true;
                    }
                }
                if(ok){ except++; if((int)exlist.size()<5) exlist.push_back(al);
                    if(dimI!=2){ cerr<<"exception dim !=2\n"; exit(2);}
                } else { cerr<<"bad nonexception line dim "<<dimI<<"\n"; for(int x:al)cerr<<x<<" "; cerr<<"\n"; exit(3);}
            }
            return;
        }
        int lo=(pos==0 || started)?0:0;
        if(!started){
            // choose al[pos] in {0,1}, if 1 then started and remaining? Actually enumerate all with leading 1:
            al[pos]=1;
            rec(pos+1,1);
            al[pos]=0;
            rec(pos+1,0);
        } else {
            for(int v=0;v<p;v++){ al[pos]=v; rec(pos+1,1); }
        }
    };
    rec(0,0);
    cout<<"p="<<p<<" projective_lines="<<total<<" dimI!=1="<<bad<<" exceptional="<<except<<"\n";
    return 0;
}
