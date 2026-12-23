#include <stdio.h>
#include <string.h>
#define P 3
int add(int x,int y){x+=y; if(x>=P)x-=P; return x;}
int mul(int x,int y){return (x*y)%P;}
void mm(int A[4],int B[4],int C[4]){
  C[0]=add(mul(A[0],B[0]),mul(A[1],B[2]));
  C[1]=add(mul(A[0],B[1]),mul(A[1],B[3]));
  C[2]=add(mul(A[2],B[0]),mul(A[3],B[2]));
  C[3]=add(mul(A[2],B[1]),mul(A[3],B[3]));
}
int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int al[6];
// span basis in F3^64
int bas[64][64]; int has[64]; int rk;
void clear_basis(){memset(has,0,sizeof(has)); rk=0;}
void insert_tensor(int *vin){
  int v[64]; memcpy(v,vin,64*sizeof(int));
  for(int col=0;col<64;col++){
    if(v[col]){
      if(!has[col]){
        int inv=1; while((v[col]*inv)%P!=1) inv++;
        for(int k=0;k<64;k++) bas[col][k]=mul(v[k],inv);
        has[col]=1; rk++;
        for(int j=0;j<64;j++) if(j!=col && has[j] && bas[j][col]){
          int f=bas[j][col];
          for(int k=0;k<64;k++) bas[j][k]=add(bas[j][k], P-mul(f,bas[col][k]));
        }
        return;
      } else {
        int f=v[col];
        for(int k=0;k<64;k++) v[k]=add(v[k], P-mul(f,bas[col][k]));
      }
    }
  }
}
// evaluate f(a,b,c) output 4 entries
void fval(int a[4],int b[4],int c[4],int out[4]){
  int x[3][4], tmp[4], w[4];
  memcpy(x[0],a,4*sizeof(int)); memcpy(x[1],b,4*sizeof(int)); memcpy(x[2],c,4*sizeof(int));
  out[0]=out[1]=out[2]=out[3]=0;
  for(int pi=0;pi<6;pi++){
    mm(x[perms[pi][0]],x[perms[pi][1]],tmp);
    mm(tmp,x[perms[pi][2]],w);
    int ak=al[pi];
    if(ak) for(int r=0;r<4;r++) out[r]=add(out[r], mul(ak,w[r]));
  }
}
// nullspace of 4x4 matrix M (rows equations, cols a variables) over F3, return basis vectors in ns[4][4], count
int nullspace4(int M[4][4], int ns[4][4]){
  int B[4][4]; memcpy(B,M,sizeof(B));
  int piv[4]; int rr=0; int pivcol[4];
  for(int col=0;col<4;col++){
    int pw=-1;
    for(int i=rr;i<4;i++) if(B[i][col]) {pw=i;break;}
    if(pw<0) continue;
    if(pw!=rr){ for(int k=0;k<4;k++){int t=B[rr][k];B[rr][k]=B[pw][k];B[pw][k]=t;} }
    int inv=1; while((B[rr][col]*inv)%P!=1) inv++;
    for(int k=0;k<4;k++) B[rr][k]=mul(B[rr][k],inv);
    for(int i=0;i<4;i++) if(i!=rr && B[i][col]){
      int f=B[i][col];
      for(int k=0;k<4;k++) B[i][k]=add(B[i][k], P-mul(f,B[rr][k]));
    }
    pivcol[rr]=col; rr++;
  }
  int ispiv[4]={0,0,0,0};
  for(int i=0;i<rr;i++) ispiv[pivcol[i]]=1;
  int cnt=0;
  for(int fc=0;fc<4;fc++) if(!ispiv[fc]){
    for(int k=0;k<4;k++) ns[cnt][k]=0;
    ns[cnt][fc]=1;
    for(int i=0;i<rr;i++){
      int pc=pivcol[i];
      ns[cnt][pc]= (P - B[i][fc])%P;
    }
    cnt++;
  }
  return cnt;
}
int main(){
  int total=0, fail=0, counts[5]={0,0,0,0,0};
  // enumerate projective lines: first nonzero coord =1
  int a[6];
  for(int mask=0; mask<729; mask++){ // 3^6=729
    int t=mask; for(int i=0;i<6;i++){a[i]=t%P;t/=P;}
    int nz=-1; for(int i=0;i<6;i++) if(a[i]){nz=i;break;}
    if(nz<0 || a[nz]!=1) continue;
    total++;
    for(int i=0;i<6;i++) al[i]=a[i];
    int Cp=(al[0]+al[3]+al[4])%P;
    int Cm=(al[1]+al[2]+al[5])%P;
    int rf=(Cp==0 && Cm==0)?3:4;
    int target=64-rf;
    clear_basis();
    int done=0;
    // iterate b,c in F3^4 each
    for(int bi=0; bi<81 && !done; bi++){
      int b[4]; int tt=bi; for(int i=0;i<4;i++){b[i]=tt%P;tt/=P;}
      for(int ci=0; ci<81 && !done; ci++){
        int c[4]; int ss=ci; for(int i=0;i<4;i++){c[i]=ss%P;ss/=P;}
        // build M columns: for a=e_j compute fval
        int M[4][4];
        for(int j=0;j<4;j++){
          int av[4]={0,0,0,0}; av[j]=1;
          int out[4]; fval(av,b,c,out);
          for(int r=0;r<4;r++) M[r][j]=out[r];
        }
        int ns[4][4];
        int k=nullspace4(M,ns);
        for(int q=0;q<k && !done;q++){
          int av[4]; for(int i=0;i<4;i++) av[i]=ns[q][i];
          // check a nonzero
          if(!(av[0]||av[1]||av[2]||av[3])) continue;
          int tens[64];
          for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int l=0;l<4;l++)
            tens[(i*4+j)*4+l]=mul(mul(av[i],b[j]),c[l]);
          int oldrk=rk; insert_tensor(tens);
          if(rk>=target) done=1;
          (void)oldrk;
        }
      }
    }
    counts[rf]++;
    if(!done){
      fail++;
      printf("FAIL alpha=("); for(int i=0;i<6;i++) printf("%d%s",al[i],i<5?",":""); printf(") rf=%d dimE=%d target=%d\n",rf,rk,target);
    }
  }
  printf("F3 projective lines=%d  rf=3:%d rf=4:%d  failures=%d\n",total,counts[3],counts[4],fail);
  return fail?1:0;
}
