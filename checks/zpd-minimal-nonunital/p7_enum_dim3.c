#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

static uint16_t mm[512][512]; // matrix product of 3x3 over F2 (bits row*3+col)
static uint16_t L[3];
static int mult[3][3];

static int rank9_basis(uint16_t *basis, int nv, uint16_t v){
    while(v){
        int p=31-__builtin_clz(v);
        if(basis[p]) v^=basis[p];
        else {basis[p]=v; return 1;}
    }
    return 0;
}

static int compute_ker_and_R2(int *kerdim, int *r2dim){
    // mult[i][j] 3-bit
    // mu rows: 3 rows each 9-bit tensor space (bit i*3+j)
    uint16_t rows[3]={0,0,0};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        int v=mult[i][j];
        int pos=i*3+j;
        for(int k=0;k<3;k++) if((v>>k)&1) rows[k]|=1<<pos;
    }
    // rank of 3 rows in F2^9
    uint16_t b[16]={0}; int rk=0;
    for(int k=0;k<3;k++){ uint16_t v=rows[k]; while(v){int p=31-__builtin_clz(v); if(b[p])v^=b[p]; else {b[p]=v;rk++;break;}}}
    *kerdim=9-rk;
    // simple tensors x⊗y, product mu(x,y)
    // group by product 0..7
    uint16_t group[8][64]; int cnt[8]={0};
    for(int x=1;x<8;x++)for(int y=1;y<8;y++){
        int p=0;
        for(int i=0;i<3;i++) if((x>>i)&1){
            int v=0;
            for(int j=0;j<3;j++) if((y>>j)&1) v^=mult[i][j];
            p^=v;
        }
        // tensor mask: sum_i bit x_i * y << (i*3)
        uint16_t t=0;
        for(int i=0;i<3;i++) if((x>>i)&1) t |= y<<(i*3);
        group[p][cnt[p]++]=t;
    }
    uint16_t bas[16]={0}; int dim=0;
    for(int p=0;p<8;p++){
        if(cnt[p]==0) continue;
        uint16_t base=group[p][0];
        for(int a=1;a<cnt[p];a++) if(rank9_basis(bas,0,group[p][a]^base)) dim++;
        if(p==0) if(rank9_basis(bas,0,base)) dim++;
    }
    *r2dim=dim;
    return 0;
}

int main(){
    // build matrix multiplication table: matrix bits row-major: bit (3*r+c)
    for(int A=0;A<512;A++)for(int B=0;B<512;B++){
        int C=0;
        for(int r=0;r<3;r++)for(int c=0;c<3;c++){
            int s=0;
            for(int k=0;k<3;k++) s ^= ((A>>(3*r+k))&1) & ((B>>(3*k+c))&1);
            if(s) C|=1<<(3*r+c);
        }
        mm[A][B]=C;
    }
    long long assoc=0, def=0;
    for(int a=0;a<512;a++)for(int b=0;b<512;b++)for(int c=0;c<512;c++){
        // check L0 L1 = sum_p (L0)_{p,1} L_p etc.
        // L arrays: L0=a,L1=b,L2=c; entry (row p, col j)
        int ok=1;
        int Ls[3]={a,b,c};
        for(int i=0;i<3&&ok;i++)for(int j=0;j<3&&ok;j++){
            uint16_t lhs=mm[Ls[i]][Ls[j]];
            uint16_t rhs=0;
            for(int p=0;p<3;p++) if((Ls[i]>>(3*p+j))&1) rhs^=Ls[p];
            if(lhs!=rhs) ok=0;
        }
        if(!ok) continue;
        assoc++;
        // fill mult[i][j]: coefficient of e_p in e_i e_j = bit (3*p+j) of L_i
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            int v=0;
            for(int p=0;p<3;p++) if((Ls[i]>>(3*p+j))&1) v|=1<<p;
            mult[i][j]=v;
        }
        int kd,r2; compute_ker_and_R2(&kd,&r2);
        if(r2<kd){
            def++;
            if(def<=5){
                printf("FOUND defect dim3: ker=%d R2=%d\n",kd,r2);
                for(int i=0;i<3;i++){for(int j=0;j<3;j++)printf("%d ",mult[i][j]);printf("\n");}
            }
        }
    }
    printf("associative triples=%lld, with R2<ker: %lld\n",assoc,def);
    return 0;
}
