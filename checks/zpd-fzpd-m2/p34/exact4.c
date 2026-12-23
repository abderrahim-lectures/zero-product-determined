#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint8_t MUL[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
static uint8_t INV[4]={0,1,3,2};
static uint8_t mm[256][256];
static int perms[24][4];
static uint8_t proj[85];
static inline uint8_t enc(int a,int b,int c,int d){return (uint8_t)(a|(b<<2)|(c<<4)|(d<<6));}
static inline void dec(uint8_t x,int*a,int*b,int*c,int*d){*a=x&3;*b=(x>>2)&3;*c=(x>>4)&3;*d=(x>>6)&3;}
void init(){
 for(int i=0;i<256;i++){int a0,a1,a2,a3;dec(i,&a0,&a1,&a2,&a3);
  for(int j=0;j<256;j++){int b0,b1,b2,b3;dec(j,&b0,&b1,&b2,&b3);
   mm[i][j]=enc(MUL[a0][b0]^MUL[a1][b2],MUL[a0][b1]^MUL[a1][b3],MUL[a2][b0]^MUL[a3][b2],MUL[a2][b1]^MUL[a3][b3]);
  }
 }
 int idx=0,p[4];for(p[0]=0;p[0]<4;p[0]++)for(p[1]=0;p[1]<4;p[1]++)if(p[1]!=p[0])for(p[2]=0;p[2]<4;p[2]++)if(p[2]!=p[0]&&p[2]!=p[1])for(p[3]=0;p[3]<4;p[3]++)if(p[3]!=p[0]&&p[3]!=p[1]&&p[3]!=p[2]){for(int k=0;k<4;k++)perms[idx][k]=p[k];idx++;}
 int np=0;for(int x=1;x<256;x++){int a,b,c,d;dec(x,&a,&b,&c,&d);int f=a?a:(b?b:(c?c:d));if(f==1)proj[np++]=(uint8_t)x;}
}
typedef struct{uint64_t A[4],B[4];} vec4;
static inline int topbit(vec4*v){for(int k=3;k>=0;k--){uint64_t u=v->A[k]|v->B[k];if(u)return k*64+(63-__builtin_clzll(u));}return -1;}
static inline void xorv(vec4*a,const vec4*b){for(int k=0;k<4;k++){a->A[k]^=b->A[k];a->B[k]^=b->B[k];}}
static inline void mul2(vec4*a){vec4 t=*a;for(int k=0;k<4;k++){a->A[k]=t.B[k];a->B[k]=t.A[k]^t.B[k];}}
static inline void mul3(vec4*a){vec4 t=*a;for(int k=0;k<4;k++){a->A[k]=t.A[k]^t.B[k];a->B[k]=t.A[k];}}
static inline int getv(vec4*a,int p){return ((a->A[p>>6]>>(p&63))&1)|(((a->B[p>>6]>>(p&63))&1)<<1);}
static inline void setv(vec4*a,int p,int c){uint64_t bit=1ULL<<(p&63);int k=p>>6;if(c&1)a->A[k]|=bit;if(c&2)a->B[k]|=bit;}
typedef struct{vec4 b[256];uint8_t has[256];int rank;} basis4;
static inline void binit(basis4*bs){memset(bs->has,0,sizeof(bs->has));bs->rank=0;}
static int badd(basis4*bs,vec4 v){while(1){int p=topbit(&v);if(p<0)return 0;if(!bs->has[p]){int c=getv(&v,p);if(c==2)mul3(&v);else if(c==3)mul2(&v);bs->b[p]=v;bs->has[p]=1;bs->rank++;return 1;}int c=getv(&v,p);vec4 t=bs->b[p];if(c==2)mul2(&t);else if(c==3)mul3(&t);xorv(&v,&t);}}
static void pack4(uint8_t a,uint8_t b,uint8_t c,uint8_t d,vec4*out){memset(out,0,sizeof(*out));int ea[4],eb[4],ec[4],ed[4];dec(a,&ea[0],&ea[1],&ea[2],&ea[3]);dec(b,&eb[0],&eb[1],&eb[2],&eb[3]);dec(c,&ec[0],&ec[1],&ec[2],&ec[3]);dec(d,&ed[0],&ed[1],&ed[2],&ed[3]);for(int i0=0;i0<4;i0++){int v0=ea[i0];if(!v0)continue;for(int i1=0;i1<4;i1++){int v1=eb[i1];if(!v1)continue;int s01=MUL[v0][v1];for(int i2=0;i2<4;i2++){int v2=ec[i2];if(!v2)continue;int s012=MUL[s01][v2];for(int i3=0;i3<4;i3++){int v3=ed[i3];if(!v3)continue;int vv=MUL[s012][v3];if(!vv)continue;setv(out,i0*64+i1*16+i2*4+i3,vv);}}}}}
uint8_t eval4(uint8_t*a,uint8_t*b,uint8_t*c,uint8_t*d,uint8_t coeff[24]){
 uint8_t val[4]={0,0,0,0};uint8_t ms[4]={*a,*b,*c,*d};
 for(int w=0;w<24;w++){int cf=coeff[w];if(!cf)continue;uint8_t x=ms[perms[w][0]];x=mm[x][ms[perms[w][1]]];x=mm[x][ms[perms[w][2]]];x=mm[x][ms[perms[w][3]]];int co[4];dec(x,&co[0],&co[1],&co[2],&co[3]);int sc[4];sc[0]=MUL[cf][co[0]];sc[1]=MUL[cf][co[1]];sc[2]=MUL[cf][co[2]];sc[3]=MUL[cf][co[3]];for(int k=0;k<4;k++)val[k]^=sc[k];}
 return enc(val[0],val[1],val[2],val[3]);
}
int dimU(uint8_t coeff[24]){
 uint8_t bm[4]={1,4,16,64};int has[4]={0};uint8_t bv[4][4];
 for(int ia=0;ia<4;ia++)for(int ib=0;ib<4;ib++)for(int ic=0;ic<4;ic++)for(int id=0;id<4;id++){
  uint8_t val=eval4(&bm[ia],&bm[ib],&bm[ic],&bm[id],coeff);if(!val)continue;int v[4];dec(val,&v[0],&v[1],&v[2],&v[3]);
  while(1){int p=-1;for(int k=3;k>=0;k--)if(v[k]){p=k;break;}if(p<0)break;if(!has[p]){int s=INV[v[p]];for(int k=0;k<4;k++)bv[p][k]=MUL[s][v[k]];has[p]=1;break;}int c=v[p];for(int k=0;k<4;k++)v[k]^=MUL[c][bv[p][k]];}
 }
 int r=0;for(int k=0;k<4;k++)r+=has[k];return r;
}
// kernel of 4x4 matrix M[row][col] over GF4, return basis vectors d length4 in cols
int kernel4(uint8_t M[4][4], uint8_t ker[4][4]){
 // copy rows
 uint8_t A[4][4]; memcpy(A,M,16);
 int pivrow=0; int pivcol[4]; int where[4]={-1,-1,-1,-1};
 for(int col=0;col<4 && pivrow<4;col++){
  int sel=-1;for(int r=pivrow;r<4;r++)if(A[r][col]){sel=r;break;}
  if(sel<0)continue;
  if(sel!=pivrow){for(int k=0;k<4;k++){uint8_t t=A[sel][k];A[sel][k]=A[pivrow][k];A[pivrow][k]=t;}}
  int inv=INV[A[pivrow][col]];for(int k=0;k<4;k++)A[pivrow][k]=MUL[inv][A[pivrow][k]];
  for(int r=0;r<4;r++)if(r!=pivrow&&A[r][col]){int c=A[r][col];for(int k=0;k<4;k++)A[r][k]^=MUL[c][A[pivrow][k]];}
  where[col]=pivrow;pivcol[pivrow]=col;pivrow++;
 }
 int rank=pivrow;int nk=0;
 for(int fcol=0;fcol<4;fcol++) if(where[fcol]<0){
  uint8_t v[4]={0,0,0,0};v[fcol]=1;
  for(int r=0;r<rank;r++){int pc=pivcol[r];v[pc]=A[r][fcol];} // since Rx=0: x_pc + sum A[r][fcol]*x_fcol=0 -> x_pc=A[r][fcol] char2
  for(int k=0;k<4;k++)ker[nk][k]=v[k];nk++;
 }
 return nk;
}

int main(int argc,char**argv){
 init();
 uint8_t coeff[24]={0};int ai=1;
 if(strcmp(argv[1],"--coeff")==0){for(int i=0;i<24;i++)coeff[i]=atoi(argv[2+i]);ai=2+24;}
 else {uint32_t mask=(uint32_t)strtoul(argv[1],NULL,16);for(int i=0;i<24;i++)coeff[i]=(mask>>i)&1;ai=2;}
 int checkw=0;int wcoeff[256];int wnz=0;int widx[256];
 if(ai<argc && strcmp(argv[ai],"--witness")==0){checkw=1;ai++;int k=0;while(ai<argc && k<256){wcoeff[k]=atoi(argv[ai]);if(wcoeff[k]){widx[wnz]=k;wnz++;}ai++;k++;}}
 // compute dimU
 int du=dimU(coeff);
 // exact E via projective triples
 basis4 bs;binit(&bs);
 long det0=0,nkern=0,ntrip=0;
 uint8_t bm[4]={1,4,16,64};
 int badw=0; long tested=0, failed=0;
 for(int ia=0;ia<85;ia++)for(int ib=0;ib<85;ib++)for(int ic=0;ic<85;ic++){
  uint8_t a=proj[ia],b=proj[ib],c=proj[ic];ntrip++;
  uint8_t M[4][4];
  for(int col=0;col<4;col++){uint8_t val=eval4(&a,&b,&c,&bm[col],coeff);int co[4];dec(val,&co[0],&co[1],&co[2],&co[3]);for(int row=0;row<4;row++)M[row][col]=co[row];}
  uint8_t ker[4][4];int nk=kernel4(M,ker);
  if(nk>0){
   det0++;
   // if witness check: compute lambda_k = phi(a,b,c,E_k)
   if(checkw){
    uint8_t lambda[4]={0,0,0,0};
    // evaluate phi via sparse coeff index base4 digits i0..i3
    int ea[4],eb[4],ec[4];
    dec(a,&ea[0],&ea[1],&ea[2],&ea[3]);dec(b,&eb[0],&eb[1],&eb[2],&eb[3]);dec(c,&ec[0],&ec[1],&ec[2],&ec[3]);
    for(int t=0;t<wnz;t++){int idx=widx[t];int i3=idx&3;int z=idx>>2;int i2=z&3;z>>=2;int i1=z&3;z>>=2;int i0=z&3;
     int v=MUL[MUL[ea[i0]][eb[i1]]][ec[i2]]; // multiply coeff too
     v=MUL[wcoeff[idx]][v];
     // E_{i3} matrix as fourth slot: phi is a 4-linear form on matrix entries; phi(a,b,c,d)=sum coeff[Index] a_{i0}b_{i1}c_{i2}d_{i3}. For d=E_col where matrix entry col has 1, lambda_col= sum_{i3=col} ...
     lambda[i3]^=v;
    }
    // check lambda orthogonal to kernel basis: sum_col lambda[col]*ker[k][col]==0
    for(int k=0;k<nk;k++){int s=0;for(int col=0;col<4;col++)s^=MUL[lambda[col]][ker[k][col]];if(s){badw++;break;}}
    tested++;
   }
   for(int k=0;k<nk;k++){
    // d matrix code from ker[k] cols (entries order 0..3)
    uint8_t d=enc(ker[k][0],ker[k][1],ker[k][2],ker[k][3]);
    vec4 tv;pack4(a,b,c,d,&tv);badd(&bs,tv);nkern++;
   }
  }
  if(bs.rank>=256-du && !checkw) goto done; // optional early stop? For exact rank if positive can stop; for witness check need all triples
 }
done:
 printf("dimU %d target %d rank %d ntrip %ld det0 %ld nkern %ld",du,256-du,bs.rank,ntrip,det0,nkern);
 if(checkw)printf(" witness_bad %d tested %ld",badw,tested);
 printf("\n");
 return 0;
}
