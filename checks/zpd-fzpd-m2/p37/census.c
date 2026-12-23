/* Exact finite-field census for degree-3 f-zpd on M_2(F_q).
   Field q in {2,3,4,5,7,8,9,11,13,16,17,19?} -- table sized up to q<=17 only.
   We support q<=17.  Enumerates projective coefficient lines, reduces by G=S3xC2,
   certifies positives by actual zero triples whose tensors span 64-r_f dimensions.
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef struct {
    int q, p, is_char2;
    uint8_t add[33][33], sub[33][33], mul[33][33], inv[33];
} Field;
static Field F;

static int is_prime(int n){ if(n<2)return 0; for(int d=2;d*d<=n;d++) if(n%d==0)return 0; return 1; }

static void build_field(int q){
    F.q=q; F.is_char2=0; F.p=q;
    if(q==4||q==8||q==16||q==32){
        F.is_char2=1; F.p=2;
        int mod = (q==4?0b111:(q==8?0b1011:(q==16?0b10011:0b100101)));
        for(int a=0;a<q;a++) for(int b=0;b<q;b++){
            int r=0, x=a, y=b;
            while(y){ if(y&1) r^=x; y>>=1; x<<=1; if(x&q) x^=mod; }
            F.mul[a][b]=(uint8_t)r;
            F.add[a][b]=(uint8_t)(a^b);
            F.sub[a][b]=(uint8_t)(a^b);
        }
    } else if(q==9){
        F.p=3;
        for(int a=0;a<9;a++) for(int b=0;b<9;b++){
            int a0=a%3,a1=a/3,b0=b%3,b1=b/3;
            int s0=(a0+b0)%3, s1=(a1+b1)%3;
            int d0=(a0-b0+3)%3, d1=(a1-b1+3)%3;
            int m0=(a0*b0 + 2*a1*b1)%3;
            int m1=(a0*b1 + a1*b0)%3;
            F.add[a][b]=(uint8_t)(s0+3*s1);
            F.sub[a][b]=(uint8_t)(d0+3*d1);
            F.mul[a][b]=(uint8_t)(m0+3*m1);
        }
    } else {
        if(!is_prime(q)){ fprintf(stderr,"unsupported q=%d\n",q); exit(1); }
        // recognize F_3 etc prime
        for(int a=0;a<q;a++) for(int b=0;b<q;b++){
            F.add[a][b]=(uint8_t)((a+b)%q);
            F.sub[a][b]=(uint8_t)((a-b+q)%q);
            F.mul[a][b]=(uint8_t)((a*b)%q);
        }
    }
    for(int a=0;a<q;a++){
        F.inv[a]=0;
        if(a!=0){
            for(int b=1;b<q;b++) if(F.mul[a][b]==1){ F.inv[a]=(uint8_t)b; break; }
        }
    }
}
static inline uint8_t addf(uint8_t a,uint8_t b){return F.add[a][b];}
static inline uint8_t subf(uint8_t a,uint8_t b){return F.sub[a][b];}
static inline uint8_t mulf(uint8_t a,uint8_t b){return F.mul[a][b];}
static inline uint8_t invf(uint8_t a){return F.inv[a];}

/* ---------- G action ---------- */
static int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
static int pidx[27];
static int gmap[12][6];
static void build_action(void){
    for(int i=0;i<27;i++) pidx[i]=-1;
    for(int k=0;k<6;k++){ int idx=perms[k][0]*9+perms[k][1]*3+perms[k][2]; pidx[idx]=k; }
    for(int pi=0;pi<6;pi++) for(int rev=0;rev<2;rev++){
        int g=pi*2+rev;
        for(int k=0;k<6;k++){
            int q[3]={perms[k][0],perms[k][1],perms[k][2]};
            if(rev){ int t=q[0];q[0]=q[2];q[2]=t; }
            for(int j=0;j<3;j++) q[j]=perms[pi][q[j]];
            int idx=q[0]*9+q[1]*3+q[2];
            gmap[g][k]=pidx[idx];
        }
    }
}
static void transform(const uint8_t a[6], int g, uint8_t out[6]){
    for(int k=0;k<6;k++) out[gmap[g][k]]=a[k];
}
static void normalize(uint8_t v[6]){
    int i=0; while(i<6 && v[i]==0) i++;
    if(i==6) return;
    uint8_t iv=invf(v[i]);
    for(int j=0;j<6;j++) v[j]=mulf(iv,v[j]);
}
static int lexless(const uint8_t a[6], const uint8_t b[6]){
    for(int i=0;i<6;i++){ if(a[i]!=b[i]) return a[i]<b[i]; }
    return 0;
}
static void canon_min(const uint8_t a[6], uint8_t out[6]){
    uint8_t tmp[6];
    int first=1;
    for(int g=0;g<12;g++){
        transform(a,g,tmp); normalize(tmp);
        if(first || lexless(tmp,out)){ memcpy(out,tmp,6); first=0; }
    }
}
static int orbit_size(const uint8_t a[6]){
    uint8_t imgs[12][6]; int n=0;
    for(int g=0;g<12;g++){
        uint8_t tmp[6]; transform(a,g,tmp); normalize(tmp);
        int seen=0;
        for(int i=0;i<n;i++) if(memcmp(imgs[i],tmp,6)==0){seen=1;break;}
        if(!seen) memcpy(imgs[n++],tmp,6);
    }
    return n;
}

/* ---------- matrix ops ---------- */
static inline void matmul(const uint8_t A[4], const uint8_t B[4], uint8_t C[4]){
    C[0]=addf(mulf(A[0],B[0]),mulf(A[1],B[2]));
    C[1]=addf(mulf(A[0],B[1]),mulf(A[1],B[3]));
    C[2]=addf(mulf(A[2],B[0]),mulf(A[3],B[2]));
    C[3]=addf(mulf(A[2],B[1]),mulf(A[3],B[3]));
}

/* M[i][t] = i-th entry of f(e_t,b,c), where a=e_t */
static inline void slice_matrix(const uint8_t alpha[6], const uint8_t b[4], const uint8_t c[4], uint8_t M[4][4]){
    uint8_t BC[4], CB[4];
    matmul(b,c,BC); matmul(c,b,CB);
    uint8_t a0=alpha[0],a1=alpha[1],a2=alpha[2],a3=alpha[3],a4=alpha[4],a5=alpha[5];
    for(int t=0;t<4;t++){
        int r=t>>1, cc=t&1;
        uint8_t col[4]={0,0,0,0};
        // word 0: a*BC  (out row r = row cc of BC)
        if(a0){ col[2*r]  =addf(col[2*r],  mulf(a0,BC[2*cc]));
                col[2*r+1]=addf(col[2*r+1],mulf(a0,BC[2*cc+1])); }
        // word 1: a*CB
        if(a1){ col[2*r]  =addf(col[2*r],  mulf(a1,CB[2*cc]));
                col[2*r+1]=addf(col[2*r+1],mulf(a1,CB[2*cc+1])); }
        // word 3: BC*a (column cc = column r of BC)
        if(a3){ col[cc]   =addf(col[cc],   mulf(a3,BC[r]));
                col[2+cc] =addf(col[2+cc], mulf(a3,BC[2+r])); }
        // word 5: CB*a
        if(a5){ col[cc]   =addf(col[cc],   mulf(a5,CB[r]));
                col[2+cc] =addf(col[2+cc], mulf(a5,CB[2+r])); }
        // word 2: b*a*c outer product col_r(b) x row_cc(c)
        if(a2){
            for(int i=0;i<2;i++){
                uint8_t u=mulf(a2,b[2*i+r]);
                col[2*i]  =addf(col[2*i],  mulf(u,c[2*cc]));
                col[2*i+1]=addf(col[2*i+1],mulf(u,c[2*cc+1]));
            }
        }
        // word 4: c*a*b
        if(a4){
            for(int i=0;i<2;i++){
                uint8_t u=mulf(a4,c[2*i+r]);
                col[2*i]  =addf(col[2*i],  mulf(u,b[2*cc]));
                col[2*i+1]=addf(col[2*i+1],mulf(u,b[2*cc+1]));
            }
        }
        for(int i=0;i<4;i++) M[i][t]=col[i];
    }
}

/* kernel of 4x4 matrix M (rows i, cols t); returns nullity d, fills ker[d][4] */
static int kernel4(uint8_t M[4][4], uint8_t ker[4][4]){
    uint8_t A[4][4]; memcpy(A,M,16);
    int pivrow[4], pivcol[4], rank=0;
    for(int col=0;col<4 && rank<4;col++){
        int pr=-1; for(int i=rank;i<4;i++) if(A[i][col]) {pr=i;break;}
        if(pr<0) continue;
        if(pr!=rank){ uint8_t tmp[4]; memcpy(tmp,A[rank],4); memcpy(A[rank],A[pr],4); memcpy(A[pr],tmp,4); }
        uint8_t iv=invf(A[rank][col]);
        for(int j=0;j<4;j++) A[rank][j]=mulf(iv,A[rank][j]);
        for(int i=0;i<4;i++) if(i!=rank && A[i][col]){
            uint8_t f=A[i][col];
            for(int j=0;j<4;j++) A[i][j]=subf(A[i][j],mulf(f,A[rank][j]));
        }
        pivrow[rank]=rank; pivcol[rank]=col; rank++;
    }
    int ispiv[4]={0,0,0,0}; for(int i=0;i<rank;i++) ispiv[pivcol[i]]=1;
    int d=0;
    for(int f=0;f<4;f++) if(!ispiv[f]){
        for(int j=0;j<4;j++) ker[d][j]=0;
        ker[d][f]=1;
        for(int i=0;i<rank;i++){
            int pc=pivcol[i];
            ker[d][pc]=subf(0,A[i][f]);
        }
        d++;
    }
    return d;
}

/* ---------- zero-tensor rank management ---------- */
typedef struct {
    uint8_t basis[64][64];
    uint8_t has[64];
    int rank;
} RankBasis;

static void rb_init(RankBasis *rb){ memset(rb,0,sizeof(*rb)); }
static int rb_insert(RankBasis *rb, const uint8_t v[64]){
    uint8_t tmp[64]; memcpy(tmp,v,64);
    for(int p=0;p<64;p++){
        if(!tmp[p]) continue;
        if(rb->has[p]){
            uint8_t f=tmp[p];
            const uint8_t *row=rb->basis[p];
            for(int j=p;j<64;j++) tmp[j]=subf(tmp[j],mulf(f,row[j]));
        } else {
            uint8_t iv=invf(tmp[p]);
            for(int j=p;j<64;j++) tmp[j]=mulf(iv,tmp[j]);
            memcpy(rb->basis[p],tmp,64);
            rb->has[p]=1; rb->rank++;
            return 1;
        }
    }
    return 0;
}

/* ---------- random ---------- */
static inline uint64_t rng_next(uint64_t *s){
    uint64_t x=*s; x^=x>>12; x^=x<<25; x^=x>>27; *s=x; return x*2685821657736338717ULL;
}
static inline uint8_t rnd_elt(uint64_t *s){
    uint64_t r=rng_next(s);
    return (uint8_t)(((r>>32)*(uint64_t)F.q)>>32);
}

typedef struct {
    uint8_t alpha[6];
    uint8_t orbit_size;
    uint8_t status;   // 1 positive certified, 0 suspect/negative
    uint8_t rf, target, count;
    uint32_t nsamples;
    uint8_t *triples; // count*12 bytes
} RepResult;
static RepResult *results;
static int NREPS;

#define MAX_STALL 12000
#define MAX_ITER 400000

static void process_rep(int idx){
    const uint8_t *al=results[idx].alpha;
    uint8_t cp=addf(addf(al[0],al[3]),al[4]);
    uint8_t cm=addf(addf(al[1],al[2]),al[5]);
    int rf=(cp==0 && cm==0)?3:4;
    int target=64-rf;
    results[idx].rf=rf; results[idx].target=target;
    uint8_t *triples=malloc((size_t)target*12);
    RankBasis rb; rb_init(&rb);
    int count=0;
    uint64_t seed = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)(idx+1)*0xbf58476d1ce4e5b9ULL) ^ ((uint64_t)F.q<<52);
    if(seed==0) seed=1;
    int stall=0;
    uint32_t it=0;
    uint8_t b[4],c[4],M[4][4],ker[4][4],avec[4],vec[64];
    for(it=0; it<(uint32_t)MAX_ITER; it++){
        for(int i=0;i<4;i++){ b[i]=rnd_elt(&seed); c[i]=rnd_elt(&seed); }
        slice_matrix(al,b,c,M);
        int d=kernel4(M,ker);
        int gained=0;
        for(int kk=0;kk<d;kk++){
            memcpy(avec,ker[kk],4);
            int nz=0; for(int i=0;i<4;i++) if(avec[i]) nz=1;
            if(!nz) continue;
            for(int i=0;i<4;i++) for(int j=0;j<4;j++){
                uint8_t ab=mulf(avec[i],b[j]);
                for(int k=0;k<4;k++) vec[(i*4+j)*4+k]=mulf(ab,c[k]);
            }
            if(rb_insert(&rb,vec)){
                memcpy(triples+count*12,avec,4);
                memcpy(triples+count*12+4,b,4);
                memcpy(triples+count*12+8,c,4);
                count++; gained=1;
                if(rb.rank==target) goto done;
            }
        }
        if(gained) stall=0; else stall++;
        if(stall>MAX_STALL) break;
    }
done:
    results[idx].nsamples=it+1;
    results[idx].count=(uint8_t)count;
    if(rb.rank==target){
        results[idx].status=1;
        results[idx].triples=triples;
    } else {
        results[idx].status=0;
        results[idx].triples=NULL;
        free(triples);
    }
}

/* ---------- enumeration of projective lines ---------- */
static long long ipow(long long a,int e){ long long r=1; while(e--) r*=a; return r; }

static void enumerate_reps(void){
    long long total=(ipow(F.q,6)-1)/(F.q-1);
    long long cap=total/8+10000; if(cap>total) cap=total;
    results=malloc(sizeof(RepResult)*cap);
    NREPS=0;
    uint8_t a[6];
    // enumerate normalized lines
    for(int pos=0;pos<6;pos++){
        for(int i=0;i<pos;i++) a[i]=0;
        a[pos]=1;
        int rem=5-pos;
        long long cnt=ipow(F.q,rem);
        for(long long idx=0; idx<cnt; idx++){
            long long v=idx;
            for(int j=pos+1;j<6;j++){ a[j]=(uint8_t)(v%F.q); v/=F.q; }
            uint8_t canon[6];
            canon_min(a,canon);
            if(memcmp(canon,a,6)==0){
                if(NREPS>=cap){ fprintf(stderr,"cap exceeded\n"); exit(1); }
                memcpy(results[NREPS].alpha,a,6);
                results[NREPS].orbit_size=(uint8_t)orbit_size(a);
                NREPS++;
            }
        }
    }
    fprintf(stderr,"[q=%d] total projective lines=%lld reps=%d\n",F.q,total,NREPS);
}

static void run_census(const char *certfile, const char *summaryfile, int limit){
    double t0=omp_get_wtime();
    enumerate_reps();
    double t1=omp_get_wtime();
    int nrun=(limit>0 && limit<NREPS)?limit:NREPS;
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<nrun;i++) process_rep(i);
    double t2=omp_get_wtime();
    // summaries
    long long pos_lines=0, neg_lines=0;
    long long orb_sum=0;
    int npos=0, nneg=0, nrunpos=0,nrunneg=0;
    long long rf3=0, rf4=0, neg_rf3=0, neg_rf4=0;
    int hist[13]={0};
    long long maxsamp=0; double sumsamp=0;
    for(int i=0;i<NREPS;i++){
        orb_sum+=results[i].orbit_size;
        hist[results[i].orbit_size]++;
        if(i<nrun){
            if(results[i].status==1){ nrunpos++; }
            else { nrunneg++; }
        }
    }
    // For full runs all processed; partial runs stats cover only processed
    for(int i=0;i<nrun;i++){
        if(results[i].status==1){
            npos++;
            pos_lines+=results[i].orbit_size;
            if(results[i].rf==3) rf3+=results[i].orbit_size; else rf4+=results[i].orbit_size;
            if(results[i].nsamples>maxsamp) maxsamp=results[i].nsamples;
            sumsamp+=results[i].nsamples;
        } else {
            nneg++;
            neg_lines+=results[i].orbit_size;
            if(results[i].rf==3) neg_rf3+=results[i].orbit_size; else neg_rf4+=results[i].orbit_size;
        }
    }
    double t3=omp_get_wtime();
    printf("q=%d total_lines=%lld orbit_sum=%lld reps=%d processed=%d\n",F.q,(ipow(F.q,6)-1)/(F.q-1),orb_sum,NREPS,nrun);
    printf("positive_reps=%d positive_lines=%lld (rf3=%lld rf4=%lld) negative_reps=%d negative_lines=%lld (rf3=%lld rf4=%lld)\n",
           npos,pos_lines,rf3,rf4,nneg,neg_lines,neg_rf3,neg_rf4);
    printf("time enum=%.2fs process=%.2fs maxsamp=%lld avgsamp=%.1f\n",t1-t0,t2-t1,maxsamp, npos?sumsamp/npos:0.0);
    printf("orbit size histogram:"); for(int i=1;i<=12;i++) if(hist[i]) printf(" %d:%d",i,hist[i]); printf("\n");
    if(summaryfile){
        FILE *f=fopen(summaryfile,"w");
        if(!f){perror("summary");exit(1);}
        fprintf(f,"q total_lines orbit_sum reps processed pos_reps pos_lines rf3_lines rf4_lines neg_reps neg_lines neg_rf3_lines neg_rf4_lines time_enum time_process maxsamp\n");
        fprintf(f,"%d %lld %lld %d %d %d %lld %lld %lld %d %lld %lld %lld %.3f %.3f %lld\n",
            F.q,(ipow(F.q,6)-1)/(F.q-1),orb_sum,NREPS,nrun,npos,pos_lines,rf3,rf4,nneg,neg_lines,neg_rf3,neg_rf4,t1-t0,t2-t1,maxsamp);
        fprintf(f,"# orbit_size_histogram");
        for(int i=1;i<=12;i++) if(hist[i]) fprintf(f," %d:%d",i,hist[i]);
        fprintf(f,"\n");
        fclose(f);
    }
    if(certfile){
        FILE *f=fopen(certfile,"wb");
        if(!f){perror("cert");exit(1);}
        fwrite("FZC1",1,4,f);
        uint32_t qq=F.q, rr=NREPS, nn=nrun;
        fwrite(&qq,4,1,f); fwrite(&rr,4,1,f); fwrite(&nn,4,1,f);
        for(int i=0;i<nrun;i++){
            RepResult *R=&results[i];
            uint8_t hdr[11];
            memcpy(hdr,R->alpha,6);
            hdr[6]=R->orbit_size; hdr[7]=R->status; hdr[8]=R->rf; hdr[9]=R->target; hdr[10]=R->count;
            fwrite(hdr,1,11,f);
            uint32_t ns=R->nsamples; fwrite(&ns,4,1,f);
            if(R->status==1 && R->count>0) fwrite(R->triples,12,(size_t)R->count,f);
        }
        fclose(f);
    }
    for(int i=0;i<NREPS;i++) if(results[i].triples) free(results[i].triples);
    free(results);
}

int main(int argc,char **argv){
    if(argc<2){ fprintf(stderr,"usage: %s q [certfile summaryfile [limit]]\n",argv[0]); return 1; }
    int q=atoi(argv[1]);
    build_field(q); build_action();
    const char *cert=argc>2?argv[2]:NULL;
    const char *summ=argc>3?argv[3]:NULL;
    int limit=argc>4?atoi(argv[4]):0;
    run_census(cert,summ,limit);
    return 0;
}
