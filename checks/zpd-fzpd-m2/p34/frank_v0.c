#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int P;
static inline int fadd(int a,int b){ return P==3 ? (a+b)%3 : (a^b); }
static inline int fsub(int a,int b){ return P==3 ? (a-b+3)%3 : (a^b); }
static inline int fmul(int a,int b){ if(P==3) return (a*b)%3; static const int mt[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}}; return mt[a][b]; }
static inline int finv(int a){ if(P==3) return a==1?1:(a==2?2:0); static const int it[4]={0,1,3,2}; return it[a]; }
static int perms[24][4];
static void gen_perms(){ int idx=0; for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(j!=i)for(int k=0;k<4;k++)if(k!=i&&k!=j)for(int l=0;l<4;l++)if(l!=i&&l!=j&&l!=k){ perms[idx][0]=i;perms[idx][1]=j;perms[idx][2]=k;perms[idx][3]=l; idx++;}}
static const int B[4][4]={{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}};
static inline void mul2(const int A[4], const int Bx[4], int C[4]){
    C[0]=fadd(fmul(A[0],Bx[0]), fmul(A[1],Bx[2]));
    C[1]=fadd(fmul(A[0],Bx[1]), fmul(A[1],Bx[3]));
    C[2]=fadd(fmul(A[2],Bx[0]), fmul(A[3],Bx[2]));
    C[3]=fadd(fmul(A[2],Bx[1]), fmul(A[3],Bx[3]));
}
static int W[24][4][4][4][4][4];
static void build_W(){
    for(int sig=0;sig<24;sig++)
        for(int p=0;p<4;p++)for(int q=0;q<4;q++)for(int r=0;r<4;r++)for(int s=0;s<4;s++){
            int mats[4][4]; memcpy(mats[0],B[p],16); memcpy(mats[1],B[q],16); memcpy(mats[2],B[r],16); memcpy(mats[3],B[s],16);
            int X[4],Y[4],T[4],U[4];
            memcpy(X,mats[perms[sig][0]],16);
            mul2(X,mats[perms[sig][1]],T); mul2(T,mats[perms[sig][2]],Y); mul2(Y,mats[perms[sig][3]],U);
            for(int u=0;u<4;u++) W[sig][p][q][r][s][u]=U[u];
        }
}
// projective points in F_q^3
static int pts[30][3]; static int npts=0;
static void build_pts(){
    npts=0; int q=P;
    for(int a0=0;a0<q;a0++)for(int a1=0;a1<q;a1++)for(int a2=0;a2<q;a2++){
        int arr[3]={a0,a1,a2}; if(!a0&&!a1&&!a2) continue;
        int first=-1; for(int i=0;i<3;i++) if(arr[i]){first=i;break;}
        if(arr[first]!=1) continue;
        for(int i=0;i<3;i++) pts[npts][i]=arr[i]; npts++;
    }
}
// rank basis for 81-dim over F
static uint8_t basis81[81][81]; static int bas_has[81]; static int cur_rank;
static void rank_reset(){ memset(bas_has,0,sizeof(bas_has)); cur_rank=0; }
static int rank_insert(const uint8_t *v){
    uint8_t x[81]; memcpy(x,v,81);
    for(int i=0;i<81;i++){
        int val=x[i]; if(!val) continue;
        if(bas_has[i]){ uint8_t *b=basis81[i]; for(int j=i;j<81;j++) if(b[j]) x[j]=fsub(x[j],fmul(val,b[j])); }
        else { int iv=finv(val); for(int j=i;j<81;j++) if(x[j]) x[j]=fmul(x[j],iv); memcpy(basis81[i],x,81); bas_has[i]=1; cur_rank++; return 1; }
    }
    return 0;
}
// kernel of 4x3 matrix M (rows output u=0..3, cols d=0..2); returns dim, basis vectors d[3]
static int kernel43(const int M[4][3], int ker[3][3]){
    int A[4][3]; memcpy(A,M,sizeof(A)); int where[3]={-1,-1,-1}; int rank=0;
    for(int col=0;col<3;col++){
        int pr=-1; for(int r=rank;r<4;r++) if(A[r][col]){pr=r;break;}
        if(pr<0) continue;
        if(pr!=rank){ int tmp[3]; memcpy(tmp,A[pr],12); memcpy(A[pr],A[rank],12); memcpy(A[rank],tmp,12); }
        int iv=finv(A[rank][col]); for(int j=col;j<3;j++) if(A[rank][j]) A[rank][j]=fmul(A[rank][j],iv);
        for(int r=0;r<4;r++) if(r!=rank && A[r][col]){ int fac=A[r][col]; for(int j=col;j<3;j++) if(A[rank][j]) A[r][j]=fsub(A[r][j],fmul(fac,A[rank][j])); }
        where[col]=rank; rank++;
    }
    int dim=3-rank, cnt=0;
    for(int fc=0;fc<3;fc++) if(where[fc]<0){
        int d[3]={0,0,0}; d[fc]=1;
        for(int col=0;col<3;col++) if(where[col]>=0){
            int row=where[col], val=0;
            for(int k=0;k<3;k++) if(where[k]<0 && A[row][k]) val=fadd(val,fmul(A[row][k],d[k]));
            d[col]=fsub(0,val);
        }
        for(int i=0;i<3;i++) ker[cnt][i]=d[i]; cnt++;
    }
    return dim;
}
static uint8_t T[3][3][3][3][4];
static int dimU,nzeros;
static int eval_triple(const int av[3],const int bv[3],const int cv[3]){
    uint8_t w[3][3][3];
    for(int p=0;p<3;p++)for(int q=0;q<3;q++)for(int r=0;r<3;r++) w[p][q][r]=fmul(fmul(av[p],bv[q]),cv[r]);
    int M[4][3]; memset(M,0,sizeof(M));
    for(int u=0;u<4;u++)for(int s=0;s<3;s++){
        int acc=0;
        for(int p=0;p<3;p++)for(int q=0;q<3;q++)for(int r=0;r<3;r++){
            int ww=w[p][q][r]; if(!ww) continue;
            int tt=T[p][q][r][s][u]; if(!tt) continue;
            acc=fadd(acc,fmul(ww,tt));
        }
        M[u][s]=acc;
    }
    int ker[3][3]; int kd=kernel43(M,ker);
    if(kd>0){
        nzeros++;
        // w indexed 3^3=27; tensor index ((p*3+q)*3+r)*3+s 0..80
        uint8_t abc[27]; for(int p=0;p<3;p++)for(int q=0;q<3;q++)for(int r=0;r<3;r++) abc[(p*3+q)*3+r]=w[p][q][r];
        for(int ki=0;ki<kd;ki++){
            uint8_t tv[81];
            for(int idx=0;idx<27;idx++){ int base=idx*3; int avv=abc[idx]; for(int s=0;s<3;s++) tv[base+s]=fmul(avv,ker[ki][s]); }
            rank_insert(tv);
        }
    }
    return cur_rank==81-dimU;
}
int main(int argc,char**argv){
    if(argc<2){ fprintf(stderr,"usage: %s p [--fast N] [--screen] [--witness] [--quiet]\n",argv[0]); return 2; }
    P=atoi(argv[1]); int fast=0; long fastN=20000; int witness=0,quiet=0,screen=0;
    for(int i=2;i<argc;i++){
        if(!strcmp(argv[i],"--fast")){ fast=1; fastN=atol(argv[++i]); }
        else if(!strcmp(argv[i],"--witness")) witness=1;
        else if(!strcmp(argv[i],"--quiet")) quiet=1;
        else if(!strcmp(argv[i],"--screen")) screen=1;
    }
    gen_perms(); build_W(); build_pts();
    int alpha[24]; char line[4096];
    while(fgets(line,sizeof(line),stdin)){
        char *q=line; while(*q==' '||*q=='\t') q++;
        if(*q=='#'||*q=='\n'||*q==0) continue;
        int cnt=0; char *tok=strtok(q," \t\r\n");
        while(tok && cnt<24){ alpha[cnt++]=atoi(tok); tok=strtok(NULL," \t\r\n"); }
        if(cnt<24){ fprintf(stderr,"bad line cnt=%d\n",cnt); continue; }
        memset(T,0,sizeof(T));
        // T on W^4: basis indices p,q,r,s in 0..2
        for(int sig=0;sig<24;sig++){
            int c=alpha[sig]%P; if(!c) continue;
            for(int p=0;p<3;p++)for(int q2=0;q2<3;q2++)for(int r=0;r<3;r++)for(int s=0;s<3;s++)for(int u=0;u<4;u++){
                int w=W[sig][p][q2][r][s][u]; if(w) T[p][q2][r][s][u]=fadd(T[p][q2][r][s][u],fmul(c,w));
            }
        }
        // dimU from values on basis W^4
        uint8_t Ubasis[4][4]; int Uhas[4]={0}; dimU=0;
        for(int p=0;p<3;p++)for(int q2=0;q2<3;q2++)for(int r=0;r<3;r++)for(int s=0;s<3;s++){
            uint8_t x[4]; int nz=0; for(int u=0;u<4;u++){ x[u]=T[p][q2][r][s][u]; if(x[u]) nz=1; }
            if(!nz) continue;
            for(int i=0;i<4;i++) if(x[i]){
                if(Uhas[i]){ int fac=x[i]; for(int j=i;j<4;j++) if(Ubasis[i][j]) x[j]=fsub(x[j],fmul(fac,Ubasis[i][j])); }
                else { int iv=finv(x[i]); for(int j=i;j<4;j++) if(x[j]) x[j]=fmul(x[j],iv); memcpy(Ubasis[i],x,4); Uhas[i]=1; dimU++; break; }
            }
        }
        rank_reset(); nzeros=0; int reached=0;
        if(fast){
            uint64_t st=0x9e3779b97f4a7c15ULL ^ ((uint64_t)(alpha[0]+7*alpha[1]+31*alpha[2]+127*alpha[3]+8191*alpha[4]));
            for(long t=0;t<fastN;t++){
                st^=st<<13; st^=st>>7; st^=st<<17;
                int ia=st%npts; st^=st<<13; st^=st>>7; st^=st<<17; int ib=st%npts; st^=st<<13; st^=st>>7; st^=st<<17; int ic=st%npts;
                if(eval_triple(pts[ia],pts[ib],pts[ic])){ reached=1; break; }
            }
        }
        if(!reached && !screen){
            for(int ia=0;ia<npts && !reached;ia++)for(int ib=0;ib<npts && !reached;ib++)for(int ic=0;ic<npts;ic++){
                if(eval_triple(pts[ia],pts[ib],pts[ic])){ reached=1; break; }
            }
        }
        int target=81-dimU;
        printf("%d %d %d %d %d %d\n",cur_rank,dimU,target,(cur_rank==target),nzeros,(int)reached); fflush(stdout);
        if(witness && cur_rank<target){
            // U vectors in 81 coords: tau at output u
            static uint8_t Uvecs[4][81];
            for(int u=0;u<4;u++)for(int p=0;p<3;p++)for(int q2=0;q2<3;q2++)for(int r=0;r<3;r++)for(int s=0;s<3;s++) Uvecs[u][((p*3+q2)*3+r)*3+s]=T[p][q2][r][s][u];
            int ispiv[81]; memset(ispiv,0,sizeof(ispiv)); for(int i=0;i<81;i++) if(bas_has[i]) ispiv[i]=1;
            uint8_t Ub[81][81]; int Uhas2[81]; memset(Uhas2,0,sizeof(Uhas2));
            for(int u=0;u<4;u++){
                uint8_t x[81]; memcpy(x,Uvecs[u],81);
                for(int i=0;i<81;i++) if(x[i]){
                    if(Uhas2[i]){ int fac=x[i]; for(int j=i;j<81;j++) if(Ub[i][j]) x[j]=fsub(x[j],fmul(fac,Ub[i][j])); }
                    else { int iv=finv(x[i]); for(int j=i;j<81;j++) if(x[j]) x[j]=fmul(x[j],iv); memcpy(Ub[i],x,81); Uhas2[i]=1; break; }
                }
            }
            int found=0; uint8_t phi[81];
            for(int fc=0;fc<81 && !found;fc++) if(!ispiv[fc]){
                memset(phi,0,81); phi[fc]=1;
                for(int i=80;i>=0;i--) if(bas_has[i]){
                    int val=0; for(int j=i+1;j<81;j++) if(basis81[i][j] && phi[j]) val=fadd(val,fmul(basis81[i][j],phi[j]));
                    phi[i]=fsub(0,val);
                }
                uint8_t x[81]; memcpy(x,phi,81);
                for(int i=0;i<81;i++) if(x[i]){
                    if(Uhas2[i]){ int fac=x[i]; for(int j=i;j<81;j++) if(Ub[i][j]) x[j]=fsub(x[j],fmul(fac,Ub[i][j])); }
                    else { found=1; break; }
                }
                if(found){
                    // self-check: phi orthogonal to every basis row of E and independent of U already tested
                    int ok=1;
                    for(int bi=0;bi<81;bi++) if(bas_has[bi]){
                        int dot=0; for(int j=0;j<81;j++) if(phi[j]&&basis81[bi][j]) dot=fadd(dot,fmul(phi[j],basis81[bi][j]));
                        if(dot){ ok=0; break; }
                    }
                    if(!ok){ fprintf(stderr,"WITNESS SELF-CHECK FAILED\n"); return 3; }
                    printf("WITNESS81"); for(int i=0;i<81;i++) printf(" %d",phi[i]); printf("\n"); fflush(stdout);
                }
            }
        }
    }
    return 0;
}
