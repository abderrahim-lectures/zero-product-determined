// Exact census of degree-4 multilinear forms on M_2(F2) modulo s_4 and G=S4 x reversal.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint8_t MUL[16][16];
static int PERMS[24][4];
static uint32_t s4mask = 0xFFFFFFu;

static inline uint8_t mmul(uint8_t A, uint8_t B){
    int a00=A&1,a01=(A>>1)&1,a10=(A>>2)&1,a11=(A>>3)&1;
    int b00=B&1,b01=(B>>1)&1,b10=(B>>2)&1,b11=(B>>3)&1;
    int c00=(a00&b00)^(a01&b10), c01=(a00&b01)^(a01&b11);
    int c10=(a10&b00)^(a11&b10), c11=(a10&b01)^(a11&b11);
    return (uint8_t)(c00 | (c01<<1) | (c10<<2) | (c11<<3));
}
static void init_perms(void){
    int idx=0,p[4];
    for(p[0]=0;p[0]<4;p[0]++)for(p[1]=0;p[1]<4;p[1]++)if(p[1]!=p[0])
      for(p[2]=0;p[2]<4;p[2]++)if(p[2]!=p[0]&&p[2]!=p[1])
        for(p[3]=0;p[3]<4;p[3]++)if(p[3]!=p[0]&&p[3]!=p[1]&&p[3]!=p[2]){
            for(int k=0;k<4;k++)PERMS[idx][k]=p[k]; idx++;
        }
}
// wordval[w][(a<<12)|(b<<8)|(c<<4)|d] for bytes? For r_f we use basis tuple masks.
static uint32_t outmask[256][4]; // for basis tuple index, output entry u: 24-bit mask of words giving 1
static void init_outmask(void){
    for(int idx=0; idx<256; idx++){
        int a=1<<((idx>>6)&3), b=1<<((idx>>4)&3), c=1<<((idx>>2)&3), d=1<<(idx&3);
        for(int w=0;w<24;w++){
            uint8_t mats[4]={a,b,c,d};
            uint8_t x=mats[PERMS[w][0]];
            for(int k=1;k<4;k++) x=mmul(x,mats[PERMS[w][k]]);
            for(int u=0;u<4;u++) if((x>>u)&1) outmask[idx][u] |= (1u<<w);
        }
    }
}
// wtriple[t][w] 16-bit packed columns M_j = wordval(w, a,b,c, d=1<<j)
static uint16_t wtriple[3375][24];
static uint8_t trip_a[3375],trip_b[3375],trip_c[3375];
static void init_triple(void){
    int t=0;
    for(int a=1;a<16;a++)for(int b=1;b<16;b++)for(int c=1;c<16;c++){
        trip_a[t]=a;trip_b[t]=b;trip_c[t]=c;
        for(int w=0;w<24;w++){
            uint16_t pack=0;
            for(int j=0;j<4;j++){
                uint8_t mats[4]={a,b,c,(uint8_t)(1<<j)};
                uint8_t x=mats[PERMS[w][0]];
                for(int k=1;k<4;k++) x=mmul(x,mats[PERMS[w][k]]);
                pack |= (uint16_t)(x<<(4*j));
            }
            wtriple[t][w]=pack;
        }
        t++;
    }
}
// kernel table for 4x4 over F2: 16-bit matrix (col0 | col1<<4 | col2<<8 | col3<<12)
static uint8_t kdim[65536];
static uint8_t kbas[65536][4];
static void init_kernel(void){
    for(int m=0;m<65536;m++){
        int A[4][4];
        for(int r=0;r<4;r++)for(int c=0;c<4;c++) A[r][c]=(m>>(4*c+r))&1; // columns packed
        int where[4]={-1,-1,-1,-1}; int row=0;
        for(int col=0;col<4;col++){
            int piv=-1;
            for(int r=row;r<4;r++) if(A[r][col]){piv=r;break;}
            if(piv<0) continue;
            if(piv!=row) for(int k=0;k<4;k++){int tmp=A[piv][k];A[piv][k]=A[row][k];A[row][k]=tmp;}
            for(int r=0;r<4;r++) if(r!=row && A[r][col]) for(int k=0;k<4;k++) A[r][k]^=A[row][k];
            where[col]=row; row++;
        }
        int nk=0;
        for(int fc=0;fc<4;fc++) if(where[fc]<0){
            int d[4]={0,0,0,0}; d[fc]=1;
            for(int col=0;col<4;col++) if(where[col]>=0){
                int r=where[col], val=0;
                for(int k=0;k<4;k++) if(where[k]<0 && A[r][k]) val^=d[k];
                d[col]=val;
            }
            int v=0; for(int k=0;k<4;k++) v|=d[k]<<k;
            kbas[m][nk++]= (uint8_t)v;
        }
        kdim[m]=(uint8_t)nk;
    }
}
// pure tensor bitset lookup for (a,b,c,d)
static uint64_t tens[65536][4];
static void init_tens(void){
    for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int c=0;c<16;c++)for(int d=0;d<16;d++){
        int idx=(((a<<4)|b)<<8)|((c<<4)|d);
        // index formula (((a*16+b)*16+c)*16+d) same
        uint64_t *T=tens[idx];
        memset(T,0,32);
        for(int p=0;p<4;p++) if((a>>p)&1)
          for(int q=0;q<4;q++) if((b>>q)&1)
            for(int r=0;r<4;r++) if((c>>r)&1)
              for(int s=0;s<4;s++) if((d>>s)&1){
                  int bit=p*64+q*16+r*4+s; T[bit>>6]|=1ULL<<(bit&63);
              }
    }
}
// echelon basis 256 bits
static uint64_t bas[256][4]; static uint8_t has[256]; static int cur_rank;
static void basis_reset(void){ memset(has,0,sizeof(has)); cur_rank=0; }
static int basis_insert(const uint64_t *v){
    uint64_t x[4]={v[0],v[1],v[2],v[3]};
    while(1){
        int hi=-1;
        for(int k=3;k>=0;k--) if(x[k]){ hi=k*64+(63-__builtin_clzll(x[k])); break; }
        if(hi<0) return 0;
        if(!has[hi]){ memcpy(bas[hi],x,32); has[hi]=1; cur_rank++; return 1; }
        for(int k=0;k<4;k++) x[k]^=bas[hi][k];
    }
}
static int dimU_of(uint32_t mask){
    uint8_t b[4]; memset(b,0,4); int rk=0;
    for(int idx=0; idx<256 && rk<4; idx++){
        uint8_t v=0;
        for(int u=0;u<4;u++){
            uint32_t mm=mask & outmask[idx][u];
            if(__builtin_parity(mm)) v |= (1u<<u);
        }
        if(!v) continue;
        // insert into 4-bit basis (columns as bit vectors)
        uint8_t x=v;
        while(x){
            int hi=31-__builtin_clz(x);
            if(b[hi]) x^=b[hi];
            else { b[hi]=x; rk++; break; }
        }
    }
    return rk;
}
static int classify(uint32_t mask, int *out_dimU, int *out_rank){
    int du=dimU_of(mask);
    int target=256-du;
    basis_reset();
    // iterate triples
    for(int t=0;t<3375;t++){
        uint16_t M=0;
        uint32_t m=mask;
        while(m){
            int w=__builtin_ctz(m);
            M ^= wtriple[t][w];
            m &= m-1;
        }
        int kd=kdim[M];
        if(!kd) continue;
        int base=((trip_a[t]<<4)|trip_b[t])<<8 | (trip_c[t]<<4);
        for(int j=0;j<kd;j++){
            int d=kbas[M][j];
            basis_insert(tens[base|d]);
            if(cur_rank==target) break;
        }
        if(cur_rank==target) break;
    }
    *out_dimU=du; *out_rank=cur_rank;
    return cur_rank==target;
}
// group action tables
static uint32_t acttbl[48][3][256];
static void init_group(void){
    // word index mapping: lexicographic itertools.permutations(range(4))
    int permidx[24]; // PERMS already lexicographic? check order: generated p0..p3 lexicographic -> yes
    for(int p=0;p<24;p++) permidx[p]=p;
    int g=0;
    for(int pi=0; pi<24; pi++){
        for(int rev=0; rev<2; rev++){
            // old word tau -> new word sigma = pi o tau; if rev then rho? Let's mirror report:
            // action on coefficients: relabelling pi: beta_tau = alpha_{pi^{-1} o tau}; reversal: beta_tau = alpha_{rho(tau)}
            // We'll implement forward mapping old index j (word tau) -> new index k.
            for(int j=0;j<24;j++){
                int tau[4]; for(int k=0;k<4;k++) tau[k]=PERMS[j][k];
                int src[4];
                for(int k=0;k<4;k++){
                    // tau is word index; variable sequence tau[0..3]
                    // relabel: beta_tau = alpha_{pi^{-1} o tau}
                    if(rev){
                        // beta_tau = alpha_{rho(tau)} where rho(tau)[i]=tau[3-i]
                        int rt[4]={tau[3],tau[2],tau[1],tau[0]};
                        for(int x=0;x<4;x++) src[x]=rt[x];
                        // then relabelling pi applies: beta'_tau = beta_{pi^{-1} o tau}
                        int tmp[4];
                        for(int x=0;x<4;x++) tmp[x]=src[PERMS[pi][x]]; // hmm order matters
                        for(int x=0;x<4;x++) src[x]=tmp[x];
                    } else {
                        for(int x=0;x<4;x++) src[x]=tau[PERMS[pi][x]];
                    }
                    (void)src;
                }
                // Simpler: compute mapping by applying known actions separately below.
            }
            // Build mapping directly: compose: first reversal? We'll define group elements as (rev, pi): v -> pi^{-1}? 
            // Let's define using functions: act_rev(v): out[word tau] = v[word reversed(tau)] => old j (tau) maps to new k where reversed(tau_k)=tau? Actually out[k]=v[j] with reversed(PERM[k])=PERM[j].
            // act_rel(v, pi): out[tau] = v[pi^{-1} o tau] => old j maps to k with PERM[k]=pi o PERM[j].
            // Combined rel(pi) o rev: out[tau] = rev(v)[pi^{-1} o tau] = v[reversed(pi^{-1} o tau)].
            // We'll compute forward mapping old->new for each combination.
            g++;
        }
    }
    // implement clean using lookup of perm indices
    int pidx[24][24][24]; // not needed
    // Build perm index map: encode permutation as 8-bit (p0<<6|p1<<4|p2<<2|p3)
    static int encmap[256]; for(int i=0;i<256;i++) encmap[i]=-1;
    for(int i=0;i<24;i++){int e=(PERMS[i][0]<<6)|(PERMS[i][1]<<4)|(PERMS[i][2]<<2)|PERMS[i][3]; encmap[e]=i;}
    int gidx=0;
    for(int pi=0;pi<24;pi++){
        for(int rev=0;rev<2;rev++){
            int map[24];
            for(int j=0;j<24;j++){
                int tau[4]; for(int k=0;k<4;k++) tau[k]=PERMS[j][k];
                int w[4];
                // word of old vector index j is tau. Under action rel(pi): new word = pi o tau (since x_{tau} -> x_{pi(tau)})
                // Under rev (transpose): new word = reversed(tau)
                // Combined: apply rev first to word (if rev) then relabelling pi? Group product order irrelevant for orbit.
                if(rev){ int rt[4]={tau[3],tau[2],tau[1],tau[0]}; for(int k=0;k<4;k++) w[k]=rt[k]; }
                else { for(int k=0;k<4;k++) w[k]=tau[k]; }
                // rel(pi): coefficient at new word pi o w gets old coeff at w
                int nw[4]; for(int k=0;k<4;k++) nw[k]=PERMS[pi][w[k]];
                int e=(nw[0]<<6)|(nw[1]<<4)|(nw[2]<<2)|nw[3];
                map[j]=encmap[e];
            }
            for(int b=0;b<3;b++)for(int val=0;val<256;val++){
                uint32_t out=0;
                for(int t=0;t<8;t++) if((val>>t)&1){ int j=8*b+t; out |= (1u<<map[j]); }
                acttbl[gidx][b][val]=out;
            }
            gidx++;
        }
    }
}
static inline uint32_t transform(int g, uint32_t v){
    return acttbl[g][0][v&255] ^ acttbl[g][1][(v>>8)&255] ^ acttbl[g][2][(v>>16)&255];
}
static uint32_t canonical(uint32_t v){
    uint32_t best=0xFFFFFFFFu;
    for(int g=0;g<48;g++){
        uint32_t y=transform(g,v);
        uint32_t a=y, b=y^s4mask;
        uint32_t m = a<b?a:b;
        if(m<best) best=m;
    }
    return best;
}
int main(int argc,char**argv){
    init_perms(); init_outmask(); init_triple(); init_kernel(); init_tens(); init_group();
    if(argc>1 && strcmp(argv[1],"--canon")==0){
        for(int i=2;i<argc;i++){ uint32_t v=(uint32_t)strtoul(argv[i],NULL,16); printf("%06x %06x\n", v, canonical(v)); }
        return 0;
    }
    // census with optional limit
    uint32_t limit = argc>1 && strcmp(argv[1],"--full")!=0 ? (uint32_t)strtoul(argv[1],NULL,0) : 0x7FFFFFu;
    const char *outpath = argc>2 ? argv[2] : "f2_d4_negative_reps.txt";
    int du=0, rk=0;
    long long reps=0, neg=0;
    FILE *fn = fopen(outpath,"w");
    if(!fn){ perror("fopen"); return 2; }
    long long dist_neg[300]={0};
    for(uint32_t v=1; v<=limit; v++){
        if(canonical(v)!=v) continue;
        reps++;
        int ok=classify(v,&du,&rk);
        if(!ok){
            neg++;
            fprintf(fn,"%06x du=%d rank=%d target=%d defect=%d\n",v,du,rk,256-du,256-du-rk);
            dist_neg[rk]++;
        }
        if(reps%20000==0) fprintf(stderr,"reps=%lld neg=%lld v=%x\n",reps,neg,v);
    }
    fclose(fn);
    printf("TOTAL REPS %lld NEGATIVE %lld\n",reps,neg);
    printf("NONZERO QUOTIENT ORBITS %lld plus the zero class under s_4\n",reps);
    return 0;
}
