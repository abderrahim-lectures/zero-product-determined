/* Exhaustive over F_2: count subspaces K <= M_3(F_2) of dimension k=4..8
   that are NOT spanned by their singular (rank <= 2) matrices.
   Enumerates all subspaces in reduced row echelon form.
   Expected: k=4 bad=5733; k=5,6,7,8 bad=0.               */
#include <stdio.h>
#include <stdint.h>
static int sing[512];
static int rk3(int v){
    int rows[3]; for(int i=0;i<3;i++) rows[i]=(v>>(3*i))&7;
    int r=0;
    for(int c=2;c>=0;c--){
        int p=-1; for(int i=r;i<3;i++) if((rows[i]>>c)&1){p=i;break;}
        if(p<0) continue;
        int t=rows[r]; rows[r]=rows[p]; rows[p]=t;
        for(int i=0;i<3;i++) if(i!=r && ((rows[i]>>c)&1)) rows[i]^=rows[r];
        r++;
    }
    return r;
}
static int spanrank(const uint16_t *els,int m){
    int bas[9]={0}, r=0;
    for(int j=0;j<m;j++){
        int v=els[j];
        while(v){ int p=31-__builtin_clz(v);
            if(bas[p]) v^=bas[p]; else {bas[p]=v; r++; break;} }
    }
    return r;
}
int main(){
    for(int v=0;v<512;v++) sing[v]=(rk3(v)<3);
    for(int k=4;k<=8;k++){
        long long total=0, bad=0;
        for(int pmask=0; pmask<512; pmask++){
            if(__builtin_popcount(pmask)!=k) continue;
            int piv[9], np=0; for(int j=0;j<9;j++) if(pmask>>j&1) piv[np++]=j;
            int fidx[9][9], fc=0;
            for(int r=0;r<k;r++){ int cnt=0;
                for(int j=piv[r]+1;j<9;j++) if(!((pmask>>j)&1)) fidx[r][cnt++]=fc++;
            }
            long long nconf=1LL<<fc;
            for(long long conf=0; conf<nconf; conf++){
                uint16_t bas[9]={0};
                for(int r=0;r<k;r++){
                    int row=1<<piv[r], cnt=0;
                    for(int j=piv[r]+1;j<9;j++) if(!((pmask>>j)&1)){
                        if((conf>>fidx[r][cnt])&1) row|=1<<j;
                        cnt++;
                    }
                    bas[r]=row;
                }
                uint16_t sg[64]; int ns=0;
                for(int mask=1; mask<(1<<k); mask++){
                    int v=0; for(int r=0;r<k;r++) if(mask>>r&1) v^=bas[r];
                    if(sing[v]) sg[ns++]=v;
                }
                total++;
                if(spanrank(sg,ns)<k) bad++;
            }
        }
        printf("k=%d total=%lld bad=%lld\n",k,total,bad);
    }
    return 0;
}
