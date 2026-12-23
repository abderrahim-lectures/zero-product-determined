#include <stdio.h>
#include <string.h>
int p=3;
int bas[64][64]; int has[64]; int rank=0;
int add(int x,int y){x+=y; if(x>=p)x-=p; return x;}
int mul(int x,int y){return (x*y)%p;}
void mm(int A[4],int B[4],int C[4]){
  C[0]=add(mul(A[0],B[0]),mul(A[1],B[2]));
  C[1]=add(mul(A[0],B[1]),mul(A[1],B[3]));
  C[2]=add(mul(A[2],B[0]),mul(A[3],B[2]));
  C[3]=add(mul(A[2],B[1]),mul(A[3],B[3]));
}
int iszero(int A[4]){return !(A[0]||A[1]||A[2]||A[3]);}
int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
void insert(int *vin){
  int v[64]; memcpy(v,vin,64*sizeof(int));
  for(int col=0;col<64;col++){
    if(v[col]){
      if(!has[col]){
        int inv=1; while((v[col]*inv)%p!=1) inv++;
        for(int k=0;k<64;k++) bas[col][k]=mul(v[k],inv);
        has[col]=1; rank++;
        // eliminate this pivot col from all other basis rows
        for(int j=0;j<64;j++) if(j!=col && has[j] && bas[j][col]){
          int f=bas[j][col];
          for(int k=0;k<64;k++) bas[j][k]=add(bas[j][k], p-mul(f,bas[col][k]));
        }
        return;
      } else {
        int f=v[col];
        for(int k=0;k<64;k++) v[k]=add(v[k], p-mul(f,bas[col][k]));
      }
    }
  }
}
int main(){
  int a[4],b[4],c[4],x[3][4],tmp[4],w[4];
  long long N=1; for(int i=0;i<12;i++) N*=p;
  long long zeros=0;
  for(long long idx=0; idx<N; idx++){
    long long t=idx;
    for(int i=0;i<4;i++){a[i]=t%p;t/=p;}
    for(int i=0;i<4;i++){b[i]=t%p;t/=p;}
    for(int i=0;i<4;i++){c[i]=t%p;t/=p;}
    memcpy(x[0],a,4*sizeof(int)); memcpy(x[1],b,4*sizeof(int)); memcpy(x[2],c,4*sizeof(int));
    int ok=1;
    for(int pi=0;pi<6 && ok;pi++){
      mm(x[perms[pi][0]],x[perms[pi][1]],tmp);
      mm(tmp,x[perms[pi][2]],w);
      if(!iszero(w)) ok=0;
    }
    if(!ok) continue;
    zeros++;
    int v[64];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)
      v[(i*4+j)*4+k]=mul(mul(a[i],b[j]),c[k]);
    insert(v);
  }
  printf("F3 universal-zero triples=%lld rank=%d ann_dim=%d\n",zeros,rank,64-rank);
  FILE*f=fopen("uz3_basis.txt","w");
  for(int col=0;col<64;col++) if(has[col]){
    for(int k=0;k<64;k++) fprintf(f,"%d ",bas[col][k]);
    fprintf(f,"\n");
  }
  fclose(f);
  return 0;
}
