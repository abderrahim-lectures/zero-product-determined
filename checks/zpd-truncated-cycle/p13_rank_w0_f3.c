#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int q,n,n2;
static int *prod; // n*n

static inline int mod3(int x){ x%=3; if(x<0)x+=3; return x; }

unsigned long long rng_state=88172645463325252ULL;
static inline unsigned long long xorshift64(void){
  unsigned long long x=rng_state;
  x^=x<<13; x^=x>>7; x^=x<<17; rng_state=x; return x;
}
static inline int rand3(void){ return (int)(xorshift64()%3ULL); }

int main(int argc,char**argv){
  q=argc>1?atoi(argv[1]):5;
  int trials=argc>2?atoi(argv[2]):200000;
  n=q*(q+1); n2=n*n;
  prod=malloc(sizeof(int)*n*n);
  for(int a=0;a<n;a++) for(int b=0;b<n;b++) prod[a*n+b]=-1;
  for(int i=0;i<q;i++){
    for(int r=0;r<=q;r++){
      int a=r*q+i;
      for(int j=0;j<q;j++){
        for(int s=0;s<=q;s++){
          int b=s*q+j;
          if(j==(i+r)%q && r+s<=q) prod[a*n+b]=(r+s)*q+i;
        }
      }
    }
  }
  // compute rank T over F3: images in 2n dimensions; rows? span of vectors length 2n
  int tn=2*n;
  int *tb=malloc(sizeof(int)*tn*tn); // basis vectors indexed pivot
  unsigned char *has=calloc(tn,1);
  int rankT=0;
  for(int a=0;a<n;a++) for(int b=0;b<n;b++){
    int v[200]; memset(v,0,sizeof(int)*tn);
    int t=prod[a*n+b]; if(t>=0) v[t]=(v[t]+1)%3;
    t=prod[b*n+a]; if(t>=0) v[n+t]=(v[n+t]+1)%3;
    // reduce
    for(int p=tn-1;p>=0;p--) if(v[p]){
      if(has[p]){
        int c=v[p]; // basis[p][p]=1
        int *bp=tb+p*tn;
        for(int j=0;j<=p;j++) if(bp[j]) v[j]=mod3(v[j]-c*bp[j]);
      } else {
        int inv=(v[p]==1?1:2);
        for(int j=0;j<=p;j++) if(v[j]) v[j]=(v[j]*inv)%3;
        memcpy(tb+p*tn,v,sizeof(int)*tn); has[p]=1; rankT++; break;
      }
    }
  }
  int kerT=n2-rankT, target=kerT-1;
  printf("q=%d n=%d mod3 rankT=%d kerT=%d target=%d\n",q,n,rankT,kerT,target); fflush(stdout);

  int *wb=malloc(sizeof(int)*(long long)n2*n2);
  unsigned char *whas=calloc(n2,1);
  int wrank=0;
  int *A=malloc(sizeof(int)*(2*n)*n);
  int *pivcol=malloc(sizeof(int)*(2*n));
  int *isfree=malloc(sizeof(int)*n);
  int *y=malloc(sizeof(int)*n);
  int x[200], v[4000];
  long long pairs=0;
  clock_t t0=clock();
  for(int tr=0;tr<trials;tr++){
    for(int i=0;i<n;i++) x[i]=rand3();
    int allzero=1; for(int i=0;i<n;i++) if(x[i]){allzero=0;break;}
    if(allzero) continue;
    // build 2n x n constraint matrix
    for(int r=0;r<2*n;r++) for(int c=0;c<n;c++) A[r*n+c]=0;
    for(int a=0;a<n;a++) if(x[a]){
      int xa=x[a];
      for(int b=0;b<n;b++){
        int t=prod[a*n+b];
        if(t>=0) A[t*n+b]=(A[t*n+b]+xa)%3;
        int t2=prod[b*n+a];
        if(t2>=0) A[(n+t2)*n+b]=(A[(n+t2)*n+b]+xa)%3;
      }
    }
    // RREF over F3
    int rows=2*n, pr=0;
    for(int c=0;c<n;c++) isfree[c]=1;
    for(int c=0;c<n && pr<rows;c++){
      int sel=-1; for(int r=pr;r<rows;r++) if(A[r*n+c]){sel=r;break;}
      if(sel<0) continue;
      int *rowr=A+pr*n, *rows2=A+sel*n;
      for(int j=0;j<n;j++){int tmp=rowr[j];rowr[j]=rows2[j];rows2[j]=tmp;}
      int inv=(rowr[c]==1?1:2); if(inv==2) for(int j=0;j<n;j++) rowr[j]=(rowr[j]*2)%3;
      for(int r=0;r<rows;r++) if(r!=pr && A[r*n+c]){
        int f=A[r*n+c]; int *rw=A+r*n;
        for(int j=0;j<n;j++) if(rowr[j]) rw[j]=mod3(rw[j]-f*rowr[j]);
      }
      pivcol[pr]=c; isfree[c]=0; pr++;
    }
    // generate one kernel vector per free col
    for(int f=0;f<n;f++) if(isfree[f]){
      memset(y,0,sizeof(int)*n); y[f]=1;
      for(int r=0;r<pr;r++){ int p=pivcol[r]; y[p]=mod3(-A[r*n+f]); }
      // check nonzero
      int nz=0; for(int i=0;i<n;i++) if(y[i]){nz=1;break;}
      if(!nz) continue;
      pairs++;
      // tensor x⊗y
      for(int i=0;i<n2;i++) v[i]=0;
      for(int a=0;a<n;a++) if(x[a]) for(int b=0;b<n;b++) if(y[b]) v[a*n+b]=(v[a*n+b]+x[a]*y[b])%3;
      // insert into wb span
      for(int p=n2-1;p>=0;p--) if(v[p]){
        if(whas[p]){
          int c=v[p]; int *bp=wb+(long long)p*n2;
          for(int j=0;j<=p;j++) if(bp[j]) v[j]=mod3(v[j]-c*bp[j]);
        } else {
          int inv=(v[p]==1?1:2);
          if(inv==2) for(int j=0;j<=p;j++) if(v[j]) v[j]=(v[j]*2)%3;
          memcpy(wb+(long long)p*n2,v,sizeof(int)*n2);
          whas[p]=1; wrank++; break;
        }
      }
      if(wrank>=target){
        double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
        printf("REACHED target=%d at tr=%d pairs=%lld rank=%d time=%.3f\n",target,tr,pairs,wrank,el);
        return 0;
      }
    }
    if(tr%100==0 && tr>0){
      double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
      printf("tr=%d pairs=%lld rank=%d time=%.3f\n",tr,pairs,wrank,el); fflush(stdout);
    }
  }
  printf("FINAL rank=%d target=%d pairs=%lld\n",wrank,target,pairs);
  return 0;
}
