#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int P;
static inline int fadd(int a,int b){ return P==3 ? (a+b)%3 : (a^b); }
static inline int fsub(int a,int b){ return P==3 ? (a-b+3)%3 : (a^b); }
static inline int fmul(int a,int b){
    if(P==3) return (a*b)%3;
    static const int mt[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    return mt[a][b];
}
static inline int finv(int a){
    if(P==3) return a==1?1:(a==2?2:0);
    static const int it[4]={0,1,3,2}; return it[a];
}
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
static int pts[100][4]; static int npts=0;
static void build_pts(){
    npts=0; int q=P;
    for(int a0=0;a0<q;a0++)for(int a1=0;a1<q;a1++)for(int a2=0;a2<q;a2++)for(int a3=0;a3<q;a3++){
        int arr[4]={a0,a1,a2,a3}; if(!a0&&!a1&&!a2&&!a3) continue;
        int first=-1; for(int i=0;i<4;i++) if(arr[i]){first=i;break;}
        if(arr[first]!=1) continue;
        for(int i=0;i<4;i++) pts[npts][i]=arr[i]; npts++;
    }
}
static uint8_t basis256[256][256]; static int bas_has[256]; static int cur_rank;
static void rank_reset(){ memset(bas_has,0,sizeof(bas_has)); cur_rank=0; }
static int rank_insert(const uint8_t *v){
    uint8_t x[256]; memcpy(x,v,256);
    for(int i=0;i<256;i++){
        int val=x[i]; if(!val) continue;
        if(bas_has[i]){ uint8_t *b=basis256[i]; for(int j=i;j<256;j++) if(b[j]) x[j]=fsub(x[j],fmul(val,b[j])); }
        else { int iv=finv(val); for(int j=i;j<256;j++) if(x[j]) x[j]=fmul(x[j],iv); memcpy(basis256[i],x,256); bas_has[i]=1; cur_rank++; return 1; }
    }
    return 0;
}
static int kernel4(const int Min[4][4], int ker[4][4]){
    int A[4][4]; memcpy(A,Min,sizeof(A)); int where[4]={-1,-1,-1,-1}; int rank=0;
    for(int col=0;col<4;col++){
        int pr=-1; for(int r=rank;r<4;r++) if(A[r][col]){pr=r;break;}
        if(pr<0) continue;
        if(pr!=rank){ int tmp[4]; memcpy(tmp,A[pr],16); memcpy(A[pr],A[rank],16); memcpy(A[rank],tmp,16); }
        int iv=finv(A[rank][col]); for(int j=col;j<4;j++) if(A[rank][j]) A[rank][j]=fmul(A[rank][j],iv);
        for(int r=0;r<4;r++) if(r!=rank && A[r][col]){ int fac=A[r][col]; for(int j=col;j<4;j++) if(A[rank][j]) A[r][j]=fsub(A[r][j],fmul(fac,A[rank][j])); }
        where[col]=rank; rank++;
    }
    int dim=4-rank, cnt=0;
    for(int fc=0;fc<4;fc++) if(where[fc]<0){
        int d[4]={0,0,0,0}; d[fc]=1;
        for(int col=0;col<4;col++) if(where[col]>=0){
            int row=where[col], val=0;
            for(int k=0;k<4;k++) if(where[k]<0 && A[row][k]) val=fadd(val,fmul(A[row][k],d[k]));
            d[col]=fsub(0,val);
        }
        for(int i=0;i<4;i++) ker[cnt][i]=d[i]; cnt++;
    }
    return dim;
}

static uint8_t T[4][4][4][4][4];
static int dimU,nzeros;
static int eval_triple(const int av[4],const int bv[4],const int cv[4], int *kdout){
    uint8_t w[4][4][4];
    for(int p=0;p<4;p++)for(int q=0;q<4;q++)for(int r=0;r<4;r++) w[p][q][r]=fmul(fmul(av[p],bv[q]),cv[r]);
    int M[4][4]; memset(M,0,sizeof(M));
    for(int s=0;s<4;s++)for(int u=0;u<4;u++){
        int acc=0;
        for(int p=0;p<4;p++)for(int q=0;q<4;q++)for(int r=0;r<4;r++){
            int ww=w[p][q][r]; if(!ww) continue;
            int tt=T[p][q][r][s][u]; if(!tt) continue;
            acc=fadd(acc,fmul(ww,tt));
        }
        M[s][u]=acc;
    }
    int MT[4][4]; for(int s=0;s<4;s++)for(int u=0;u<4;u++) MT[s][u]=M[u][s];
    int ker[4][4]; int kd=kernel4(MT,ker);
    *kdout=kd;
    if(kd>0){
        nzeros++;
        uint8_t abc[64]; for(int p=0;p<4;p++)for(int q=0;q<4;q++)for(int r=0;r<4;r++) abc[(p*4+q)*4+r]=w[p][q][r];
        for(int ki=0;ki<kd;ki++){
            uint8_t tv[256];
            for(int idx=0;idx<64;idx++){ int base=idx*4; int avv=abc[idx]; for(int s=0;s<4;s++) tv[base+s]=fmul(avv,ker[ki][s]); }
            rank_insert(tv);
        }
    }
    return cur_rank==256-dimU;
}

static uint64_t rng_state;
static inline uint64_t xrand(){ uint64_t x=rng_state; x^=x<<13; x^=x>>7; x^=x<<17; rng_state=x; return x; }

int main(int argc,char**argv){
    if(argc<2){ fprintf(stderr,"usage: %s p [--fast N] [--witness] [--quiet] < coeffs\n",argv[0]); return 2; }
    P=atoi(argv[1]); int fast=0; long fastN=20000; int witness=0, quiet=0, screen=0;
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
        for(int sig=0;sig<24;sig++){
            int c=alpha[sig]%P; if(!c) continue;
            for(int p=0;p<4;p++)for(int q2=0;q2<4;q2++)for(int r=0;r<4;r++)for(int s=0;s<4;s++)for(int u=0;u<4;u++){
                int w=W[sig][p][q2][r][s][u]; if(w) T[p][q2][r][s][u]=fadd(T[p][q2][r][s][u],fmul(c,w));
            }
        }
        // dimU
        uint8_t Ubasis[4][4]; int Uhas[4]={0}; dimU=0;
        for(int p=0;p<4;p++)for(int q2=0;q2<4;q2++)for(int r=0;r<4;r++)for(int s=0;s<4;s++){
            uint8_t x[4]; int nz=0; for(int u=0;u<4;u++){ x[u]=T[p][q2][r][s][u]; if(x[u]) nz=1; }
            if(!nz) continue;
            for(int i=0;i<4;i++) if(x[i]){
                if(Uhas[i]){ int fac=x[i]; for(int j=i;j<4;j++) if(Ubasis[i][j]) x[j]=fsub(x[j],fmul(fac,Ubasis[i][j])); }
                else { int iv=finv(x[i]); for(int j=i;j<4;j++) if(x[j]) x[j]=fmul(x[j],iv); memcpy(Ubasis[i],x,4); Uhas[i]=1; dimU++; break; }
            }
        }
        rank_reset(); nzeros=0;
        int reached=0;
        if(fast){
            rng_state=0x9e3779b97f4a7c15ULL ^ ((uint64_t)(alpha[0]+7*alpha[1]+31*alpha[2]+127*alpha[3]+8191*alpha[4]));
            for(long t=0;t<fastN;t++){
                int ia=xrand()%npts, ib=xrand()%npts, ic=xrand()%npts;
                int kd; if(eval_triple(pts[ia],pts[ib],pts[ic],&kd)){ reached=1; break; }
            }
        }
        if(!reached && !screen){
            for(int ia=0;ia<npts && !reached;ia++)for(int ib=0;ib<npts && !reached;ib++)for(int ic=0;ic<npts;ic++){
                int kd; if(eval_triple(pts[ia],pts[ib],pts[ic],&kd)){ reached=1; break; }
            }
        }
        int target=256-dimU;
        printf("%d %d %d %d %d %d\n",cur_rank,dimU,target,(cur_rank==target),nzeros,(int)reached); fflush(stdout);
        if(witness && cur_rank<target){
            static uint8_t Uvecs[4][256];
            for(int u=0;u<4;u++) for(int p=0;p<4;p++)for(int q2=0;q2<4;q2++)for(int r=0;r<4;r++)for(int s=0;s<4;s++) Uvecs[u][((p*4+q2)*4+r)*4+s]=T[p][q2][r][s][u];
            int ispiv[256]; memset(ispiv,0,sizeof(ispiv)); for(int i=0;i<256;i++) if(bas_has[i]) ispiv[i]=1;
            uint8_t Ub[256][256]; int Uhas2[256]; memset(Uhas2,0,sizeof(Uhas2));
            for(int u=0;u<4;u++){
                uint8_t x[256]; memcpy(x,Uvecs[u],256);
                for(int i=0;i<256;i++) if(x[i]){
                    if(Uhas2[i]){ int fac=x[i]; for(int j=i;j<256;j++) if(Ub[i][j]) x[j]=fsub(x[j],fmul(fac,Ub[i][j])); }
                    else { int iv=finv(x[i]); for(int j=i;j<256;j++) if(x[j]) x[j]=fmul(x[j],iv); memcpy(Ub[i],x,256); Uhas2[i]=1; break; }
                }
            }
            int found=0; uint8_t phi[256];
            for(int fc=0;fc<256 && !found;fc++) if(!ispiv[fc]){
                memset(phi,0,256); phi[fc]=1;
                for(int i=255;i>=0;i--) if(bas_has[i]){
                    int val=0;
                    for(int j=i+1;j<256;j++) if(basis256[i][j] && phi[j]) val=fadd(val,fmul(basis256[i][j],phi[j]));
                    phi[i]=fsub(0,val);
                }
                uint8_t x[256]; memcpy(x,phi,256);
                for(int i=0;i<256;i++) if(x[i]){
                    if(Uhas2[i]){ int fac=x[i]; for(int j=i;j<256;j++) if(Ub[i][j]) x[j]=fsub(x[j],fmul(fac,Ub[i][j])); }
                    else { found=1; break; }
                }
                if(found){ printf("WITNESS"); for(int i=0;i<256;i++) printf(" %d",phi[i]); printf("\n"); fflush(stdout); }
            }
        }
    }
    return 0;
}
