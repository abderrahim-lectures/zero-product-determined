/* core81.c — exact verification of the core lemma over F_p:
   for f in P_4(F_p), enumerate projective classes of x=(x0,x1,x2,x3) in V^4
   (V = A / F I, representative matrices [[c0,c1],[c2,0]], i.e. bottom-right 0),
   check whether some scalar shift lambda in F_p^4 makes f(x_i+lambda_i I)=0,
   and compute the rank in V^{tensor 4} (dim 81) of the projected pure tensors.
   Stops when rank reaches 81.  Exact, no randomness.
   Usage: core81 p target < 24 coefficients
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int P;
static int INV[16];
static int perms[24][4];
static void gen_perms(){ int idx=0; for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(j!=i)for(int k=0;k<4;k++)if(k!=i&&k!=j)for(int l=0;l<4;l++)if(l!=i&&l!=j&&l!=k){ perms[idx][0]=i;perms[idx][1]=j;perms[idx][2]=k;perms[idx][3]=l; idx++;}}
static int alpha[24];
static int proj[2000][3]; static int np;
static int mats[2000][4]; static int nm; /* shifted matrices: index = point*p + lambda */
static int P2[2000][2000][4]; /* too big? nm<=57*7=399: 399^2*4 ints ~2.5MB fine */
/* Actually for p=7 nm=399, 399^2=159k*4*4bytes=2.5MB; ok. Use static [500][500][4]. */
static int P2s[500][500][4];
static inline int madd(int a,int b){ int x=a+b; return x>=P?x-P:x; }
static inline void mul2v(const int A[4],const int B[4],int C[4]){
    C[0]=(A[0]*B[0]+A[1]*B[2])%P; C[1]=(A[0]*B[1]+A[1]*B[3])%P;
    C[2]=(A[2]*B[0]+A[3]*B[2])%P; C[3]=(A[2]*B[1]+A[3]*B[3])%P;
}
static int bas[81][81]; static int used[81]; static int rk;
static void ins(const int *v){
    int x[81]; memcpy(x,v,81*sizeof(int));
    for(int i=0;i<81;i++){
        int val=x[i]%P; if(val<0) val+=P; if(!val) continue;
        if(used[i]){ for(int j=i;j<81;j++) if(bas[i][j]) x[j]=((x[j]-val*bas[i][j])%P+P)%P; }
        else { int iv=INV[val]; for(int j=i;j<81;j++) x[j]=(x[j]*iv)%P; memcpy(bas[i],x,81*sizeof(int)); used[i]=1; rk++; return; }
    }
}
static inline int eval_f_idx(int a,int b,int c,int d,int out[4]){
    int ids[4]={a,b,c,d};
    out[0]=out[1]=out[2]=out[3]=0;
    for(int s=0;s<24;s++){
        int al=alpha[s]; if(!al) continue;
        const int *pa=P2s[ids[perms[s][0]]][ids[perms[s][1]]];
        const int *pb=P2s[ids[perms[s][2]]][ids[perms[s][3]]];
        out[0]=(out[0]+al*(pa[0]*pb[0]+pa[1]*pb[2]))%P;
        out[1]=(out[1]+al*(pa[0]*pb[1]+pa[1]*pb[3]))%P;
        out[2]=(out[2]+al*(pa[2]*pb[0]+pa[3]*pb[2]))%P;
        out[3]=(out[3]+al*(pa[2]*pb[1]+pa[3]*pb[3]))%P;
    }
    return (out[0]||out[1]||out[2]||out[3])?0:1;
}
int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: %s p [target]\n",argv[0]);return 2;}
    P=atoi(argv[1]); int target=argc>2?atoi(argv[2]):81;
    for(int i=0;i<P;i++){ INV[i]=0; if(i) for(int j=1;j<P;j++) if((i*j)%P==1) INV[i]=j; }
    for(int i=0;i<24;i++){ if(scanf("%d",&alpha[i])!=1) return 1; alpha[i]=((alpha[i]%P)+P)%P; }
    gen_perms();
    /* projective points in V = F^3 */
    np=0;
    for(int a0=0;a0<P;a0++)for(int a1=0;a1<P;a1++)for(int a2=0;a2<P;a2++){
        int arr[3]={a0,a1,a2}; if(!a0&&!a1&&!a2) continue;
        int first=-1; for(int i=0;i<3;i++) if(arr[i]){first=i;break;}
        if(arr[first]!=1) continue;
        proj[np][0]=a0;proj[np][1]=a1;proj[np][2]=a2; np++;
    }
    nm=np*P;
    /* matrix for point i and lambda l: x=(c0,c1,c2,0) + l*I with I=(1,0,0,1) */
    for(int i=0;i<np;i++)for(int l=0;l<P;l++){
        int idx=i*P+l;
        mats[idx][0]=(proj[i][0]+l)%P; mats[idx][1]=proj[i][1]; mats[idx][2]=proj[i][2]; mats[idx][3]=l;
    }
    for(int i=0;i<nm;i++)for(int j=0;j<nm;j++) mul2v(mats[i],mats[j],P2s[i][j]);
    long long checked=0, found=0;
    int out[4];
    for(int i0=0;i0<np && rk<target;i0++)for(int i1=0;i1<np && rk<target;i1++)for(int i2=0;i2<np && rk<target;i2++)for(int i3=0;i3<np && rk<target;i3++){
        checked++;
        int ok=0;
        int c0=proj[i0][0],c1=proj[i1][0],c2=proj[i2][0],c3=proj[i3][0];
        for(int l0=0;l0<P && !ok;l0++)for(int l1=0;l1<P && !ok;l1++)for(int l2=0;l2<P && !ok;l2++)for(int l3=0;l3<P && !ok;l3++){
            if(eval_f_idx(i0*P+l0,i1*P+l1,i2*P+l2,i3*P+l3,out)) ok=1;
        }
        if(ok){
            found++;
            int v[81];
            for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){
                int idx=((a*3+b)*3+c)*3+d;
                v[idx]=(proj[i0][a]*proj[i1][b]%P)*proj[i2][c]%P*proj[i3][d]%P;
            }
            ins(v);
        }
    }
    printf("p=%d alphaS=%d checked=%lld found=%lld core_rank=%d target=%d %s\n",P, ({
        int ss=0; for(int i=0;i<24;i++) ss+=alpha[i]; ss%P; }), checked,found,rk,target,(rk==target?"OK":"FAIL"));
    return rk==target?0:3;
}
