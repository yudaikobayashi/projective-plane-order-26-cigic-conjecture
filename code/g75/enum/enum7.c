/* Independent enumeration of rho-symmetric E-orbit matrices A of type A7 (n=26).
   A: 25x25, rows/cols = 7 fixed + 6 three-cycles; A[pi t][pi' j] = A[t][j].
   Conditions: entries >= 0, row sums 24, A A^T = 26 I + 22 J (columns then follow),
   fixed 7x7 block F mod 3 = incidence matrix of a Fano plane.
   Method (rows first, full vectors):
     level 0: the 7 fixed rows (F | u) double-lex ordered (rows S7, fixed cols S7, col orbits S6);
     level 1: all orbit-row candidates (v | X_0..X_5) up to row rotation,
              then 6-cliques in the compatibility graph; column-rotation group Z3^6 broken by
              "minimum element of the clique is the first element of its Z3^6-orbit" (orbits contiguous).
   Output: each full A (625 ints) on one line to stdout. Verified in full before output.
   Usage: enum7 [N=25]  (n = N+1). Generic in N with 7 fixed + (N-7)/3 orbits. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <windows.h>
static unsigned long set_idle(void){ SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS); return (unsigned long)GetPriorityClass(GetCurrentProcess()); }
#else
#include <unistd.h>
static unsigned long set_idle(void){ if (nice(19) == -1) {} return 0; } /* lowest priority; 0 = not Windows */
#endif
#include <time.h>
static unsigned long now_ms(void){ return (unsigned long)(clock() * 1000.0 / CLOCKS_PER_SEC); }

#define MAXN 31
static int N, NO, K, L; /* N=size, NO=#orbits, K = row sum = N-1, L = lambda = N-3 */
static int SQ; /* row square sum = n + L = 2N-2 ... diag of AA^T = (N+1)+(N-3) */

/* ---------- level 0 ---------- */
typedef struct { int F[7]; int u[10]; } FRow;
static FRow *frows; static int nfr, capfr;
static void add_frow(FRow *r){ if(nfr==capfr){capfr=capfr?2*capfr:1024; frows=realloc(frows,capfr*sizeof(FRow));} frows[nfr++]=*r; }

static FRow cur;
static void gen_frow(int pos, int sum, int sq, int ones){
  if (sum > K || sq > SQ) return;
  if (pos == 7 + NO){ if (sum==K && sq==SQ && ones==3) add_frow(&cur); return; }
  if (pos < 7){
    for (int x=0; x*x + sq <= SQ; x++){
      if (x%3==2) continue;
      cur.F[pos]=x; gen_frow(pos+1, sum+x, sq+x*x, ones+(x%3==1));
    }
  } else {
    for (int x=0; 3*x*x + sq <= SQ; x++){ cur.u[pos-7]=x; gen_frow(pos+1, sum+3*x, sq+3*x*x, ones); }
  }
}
static int fdot(const FRow*a,const FRow*b){int s=0;for(int c=0;c<7;c++)s+=a->F[c]*b->F[c];for(int k=0;k<NO;k++)s+=3*a->u[k]*b->u[k];return s;}
static int fcmp(const FRow*a,const FRow*b){ /* lex compare of the 13-vector */
  for(int c=0;c<7;c++) if(a->F[c]!=b->F[c]) return a->F[c]>b->F[c]?1:-1;
  for(int k=0;k<NO;k++) if(a->u[k]!=b->u[k]) return a->u[k]>b->u[k]?1:-1;
  return 0; }

static int blk[7]; /* indices into frows */
static long nblocks=0, nblocks_ok=0;
static void process_block(void); static long nsol; static int ncand; static int PARTS=1, PART=0;

static int col_ok_partial(int d){ /* columns of rows 0..d: lex non-increasing within classes, feasible bounds */
  /* lex check is done at the end; here bounds */
  for(int c=0;c<7;c++){int s=0,q=0;for(int r=0;r<=d;r++){int x=frows[blk[r]].F[c];s+=x;q+=x*x;} if(s>K||q>SQ) return 0;}
  for(int c=0;c<7;c++)for(int c2=c+1;c2<7;c2++){int s=0;for(int r=0;r<=d;r++)s+=frows[blk[r]].F[c]*frows[blk[r]].F[c2]; if(s>L) return 0;}
  for(int k=0;k<NO;k++){int s=0,q=0;for(int r=0;r<=d;r++){int x=frows[blk[r]].u[k];s+=x;q+=x*x;} if(s>K||q>SQ) return 0;}
  /* partial double-lex: prefix of column c must not be lex-smaller than prefix of column c+1 */
  for(int c=0;c+1<7;c++){ for(int r=0;r<=d;r++){int a=frows[blk[r]].F[c],b=frows[blk[r]].F[c+1]; if(a>b) break; if(a<b) return 0;} }
  for(int k=0;k+1<NO;k++){ for(int r=0;r<=d;r++){int a=frows[blk[r]].u[k],b=frows[blk[r]].u[k+1]; if(a>b) break; if(a<b) return 0;} }
  return 1;
}
static int colcmp_F(int c1,int c2){for(int r=0;r<7;r++){int a=frows[blk[r]].F[c1],b=frows[blk[r]].F[c2];if(a!=b)return a>b?1:-1;}return 0;}
static int colcmp_u(int k1,int k2){for(int r=0;r<7;r++){int a=frows[blk[r]].u[k1],b=frows[blk[r]].u[k2];if(a!=b)return a>b?1:-1;}return 0;}

static int fano_ok(void){
  int M[7][7];
  for(int r=0;r<7;r++)for(int c=0;c<7;c++) M[r][c]=frows[blk[r]].F[c]%3;
  for(int c=0;c<7;c++){int s=0;for(int r=0;r<7;r++)s+=M[r][c]; if(s!=3) return 0;}
  for(int r=0;r<7;r++)for(int r2=r+1;r2<7;r2++){int s=0;for(int c=0;c<7;c++)s+=M[r][c]*M[r2][c]; if(s!=1) return 0;}
  return 1; /* rows have 3 ones by construction; 7 lines of size 3, pairwise meeting once = Fano */
}
static void search_block(int d, int start){
  if(d==7){
    for(int c=0;c+1<7;c++) if(colcmp_F(c,c+1)<0) return;
    for(int k=0;k+1<NO;k++) if(colcmp_u(k,k+1)<0) return;
    if(!fano_ok()) return;
    /* column feasibility for fixed cols */
    for(int c=0;c<7;c++){int s=0,q=0;for(int r=0;r<7;r++){int x=frows[blk[r]].F[c];s+=x;q+=x*x;}
      if((K-s)%3||(SQ-q)%3) return; int t=(K-s)/3, qq=(SQ-q)/3; if(qq<t||((qq-t)&1)||qq*NO<t*t) return;}
    for(int c=0;c<7;c++)for(int c2=c+1;c2<7;c2++){int s=0;for(int r=0;r<7;r++)s+=frows[blk[r]].F[c]*frows[blk[r]].F[c2]; if((L-s)%3) return;}
    nblocks++; if((nblocks-1)%PARTS!=PART) return; { long s0=nsol; unsigned long t0=now_ms(); process_block(); fprintf(stderr,"block %ld: cand %d sol %ld (%lu ms)\n",nblocks,ncand,nsol-s0,(now_ms()-t0)); } return;
  }
  for(int i=start;i<nfr;i++){
    int ok=1; for(int r=0;r<d;r++) if(fdot(&frows[blk[r]],&frows[i])!=L){ok=0;break;}
    if(!ok) continue;
    blk[d]=i; if(!col_ok_partial(d)) continue;
    search_block(d+1,i+1);
  }
}

/* ---------- level 1 ---------- */
typedef struct { signed char v[7]; signed char X[10][3]; int key; } Cand;
#define CL (7+30)
static Cand *cands; static int capc;
static int cv[7], cS[10];
static int Ft[7][7], Ut[7][10]; /* current block */
static int colT[7], colQ[7], ucapS[10], ucapQ[10];

static void canon_rot(Cand*c){ /* lex-max of the X vector under simultaneous shift */
  Cand best=*c; for(int s=1;s<3;s++){ Cand t=*c; for(int k=0;k<NO;k++)for(int l=0;l<3;l++) t.X[k][l]=c->X[k][(l+s)%3];
    int cmp=0; for(int k=0;k<NO&&!cmp;k++)for(int l=0;l<3&&!cmp;l++) if(t.X[k][l]!=best.X[k][l]) cmp=t.X[k][l]>best.X[k][l]?1:-1;
    if(cmp>0) best=t; }
  *c=best; }
static Cand ctmp; static int nframe;
static void add_cand(void){ if(ncand==capc){capc=capc?2*capc:4096;cands=realloc(cands,capc*sizeof(Cand));} Cand c=ctmp; canon_rot(&c); c.key=nframe; cands[ncand++]=c; }
static void gen_X(int k, int sqleft){
  if(k==NO){ if(sqleft==0){ /* dedupe: rotation classes may be generated 3 times; keep only if canonical == itself */
      Cand c=ctmp; canon_rot(&c); if(memcmp(c.X,ctmp.X,sizeof c.X)==0) add_cand(); } return; }
  int S=cS[k];
  for(int a=0;a<=S;a++)for(int b=0;a+b<=S;b++){int c=S-a-b; int q=a*a+b*b+c*c; if(q>sqleft) continue;
    /* remaining minimal squares */
    int rem=0; for(int k2=k+1;k2<NO;k2++){int s=cS[k2]; rem+= (s/3)*(s/3)*3 + (s%3)*(2*(s/3)+1);} if(q+rem>sqleft) continue;
    if(q>ucapQ[k]) continue;
    ctmp.X[k][0]=a;ctmp.X[k][1]=b;ctmp.X[k][2]=c; gen_X(k+1,sqleft-q);}
}
static void gen_vS(int pos, int sum, int q3){ /* q3 = 3*sum v^2 + sum S^2 must end = 3*SQ - 2*... see below */
  if(sum>K) return;
  /* 3 sum v^2 + sum S^2 = TGT where TGT = 2*SQ - ... derived: 3Sv2 + SS2 = 2L + SQ  */
  int TGT = 2*L + SQ;
  if(q3>TGT) return;
  for(int r=0;r<7;r++){int s=0;for(int c=0;c<7&&c<pos;c++)s+=Ft[r][c]*cv[c]; for(int k=0;k+7<pos;k++)s+=Ut[r][k]*cS[k]; if(s>L) return;}
  if(pos==7+NO){
    if(sum!=K||q3!=TGT) return;
    for(int r=0;r<7;r++){int s=0;for(int c=0;c<7;c++)s+=Ft[r][c]*cv[c]; for(int k=0;k<NO;k++)s+=Ut[r][k]*cS[k]; if(s!=L) return;}
    int sv2=0; for(int c=0;c<7;c++) sv2+=cv[c]*cv[c];
    for(int c=0;c<7;c++) ctmp.v[c]=cv[c];
    gen_X(0, SQ - sv2); nframe++; return;
  }
  if(pos<7){ for(int x=0; 3*x<=colT[pos]*3 && x<=colT[pos] && x*x<=colQ[pos]; x++){cv[pos]=x; gen_vS(pos+1,sum+x,q3+3*x*x);} }
  else { int k=pos-7; for(int x=0; x<=ucapS[k]; x++){cS[k]=x; gen_vS(pos+1,sum+x,q3+x*x);} }
}
static int cdot(const Cand*a,const Cand*b,int m){ int s=0; for(int c=0;c<7;c++) s+=a->v[c]*b->v[c];
  for(int k=0;k<NO;k++) for(int l=0;l<3;l++) s+=a->X[k][l]*b->X[k][(l-m+3)%3]; return s; }
static int compat(const Cand*a,const Cand*b){
  { int s=0; for(int c=0;c<7;c++) s+=3*a->v[c]*b->v[c];
    for(int k=0;k<NO;k++) s+=(a->X[k][0]+a->X[k][1]+a->X[k][2])*(b->X[k][0]+b->X[k][1]+b->X[k][2]);
    if(s!=3*L) return 0; } /* sum over m of the three conditions: necessary */
  for(int m=0;m<3;m++) if(cdot(a,b,m)!=L) return 0; return 1; }

/* Z3^NO column-rotation orbits */
static int *orbid; static int *order;
static int cand_find(const Cand*c){ /* linear hash lookup */
  extern int *htab; extern int hsize; unsigned h=2166136261u; const unsigned char*p=(const unsigned char*)c; for(size_t i=0;i<CL;i++){h^=p[i];h*=16777619u;}
  for(unsigned j=h%hsize;;j=(j+1)%hsize){ if(htab[j]<0) return -1; if(memcmp(&cands[htab[j]],c,CL)==0) return htab[j]; } }
int *htab; int hsize;

static long nsol;
static int sel[10];
static int *lists[11]; static int lsz[11];
static void emit(void){
  int A[MAXN][MAXN];
  for(int r=0;r<7;r++){ for(int c=0;c<7;c++) A[r][c]=Ft[r][c]; for(int k=0;k<NO;k++)for(int l=0;l<3;l++) A[r][7+3*k+l]=Ut[r][k]; }
  for(int s=0;s<NO;s++){ Cand*c=&cands[sel[s]]; for(int i=0;i<3;i++){ int row=7+3*s+i;
    for(int cc=0;cc<7;cc++) A[row][cc]=c->v[cc];
    for(int k=0;k<NO;k++)for(int l=0;l<3;l++) A[row][7+3*k+l]=c->X[k][(l-i+3)%3]; } }
  /* full verification */
  for(int i=0;i<N;i++){ int s=0; for(int j=0;j<N;j++){ if(A[i][j]<0){fprintf(stderr,"NEG\n");exit(2);} s+=A[i][j]; } if(s!=K){fprintf(stderr,"ROWSUM\n");exit(2);} }
  for(int j=0;j<N;j++){ int s=0; for(int i=0;i<N;i++) s+=A[i][j]; if(s!=K){fprintf(stderr,"COLSUM\n");exit(2);} }
  for(int i=0;i<N;i++)for(int i2=0;i2<N;i2++){ int s=0,t=0; for(int j=0;j<N;j++){s+=A[i][j]*A[i2][j]; t+=A[j][i]*A[j][i2];}
    int want=(i==i2)?SQ:L; if(s!=want||t!=want){fprintf(stderr,"GRAM\n");exit(2);} }
  for(int i=0;i<N;i++)for(int j=0;j<N;j++) printf("%d%c",A[i][j], (i==N-1&&j==N-1)?'\n':' ');
  nsol++;
}
static void clique(int d){
  if(d==NO){ emit(); return; }
  int *Lst=lists[d]; int n=lsz[d];
  for(int a=0;a<n;a++){ int i=Lst[a];
    if(d==0 && orbid[i]!=i) continue; /* min of clique must be orbit leader */
    if(n-a < NO-d) return;
    sel[d]=i; int *nx=lists[d+1]; int m=0;
    for(int b=a+1;b<n;b++){ int j=Lst[b]; if(compat(&cands[i],&cands[j])) nx[m++]=j; }
    lsz[d+1]=m; if(m>=NO-d-1) clique(d+1);
  }
}
static int cmp_order(const void*x,const void*y){ int a=*(const int*)x,b=*(const int*)y; if(orbid[a]!=orbid[b]) return orbid[a]-orbid[b]; return a-b; }
static long totcand=0;
static void process_block(void){
  for(int r=0;r<7;r++){ for(int c=0;c<7;c++) Ft[r][c]=frows[blk[r]].F[c]; for(int k=0;k<NO;k++) Ut[r][k]=frows[blk[r]].u[k]; }
  for(int c=0;c<7;c++){int s=0,q=0;for(int r=0;r<7;r++){s+=Ft[r][c];q+=Ft[r][c]*Ft[r][c];} colT[c]=(K-s)/3; colQ[c]=(SQ-q)/3;}
  for(int k=0;k<NO;k++){int s=0,q=0;for(int r=0;r<7;r++){s+=Ut[r][k];q+=Ut[r][k]*Ut[r][k];} ucapS[k]=K-s; ucapQ[k]=SQ-q;}
  ncand=0; nframe=0; memset(&ctmp,0,sizeof ctmp);
  gen_vS(0,0,0);
  totcand+=ncand;
  if(ncand<NO) return;
  /* hash */
  hsize=4*ncand+7; htab=malloc(hsize*sizeof(int)); for(int i=0;i<hsize;i++) htab[i]=-1;
  for(int i=0;i<ncand;i++){ unsigned h=2166136261u; const unsigned char*p=(const unsigned char*)&cands[i]; for(size_t t=0;t<CL;t++){h^=p[t];h*=16777619u;}
    unsigned j=h%hsize; while(htab[j]>=0) j=(j+1)%hsize; htab[j]=i; }
  /* orbit ids under Z3^NO column rotations: orbit leader = min index (before reorder); */
  orbid=malloc(ncand*sizeof(int)); for(int i=0;i<ncand;i++) orbid[i]=-1;
  int tot=1; for(int k=0;k<NO;k++) tot*=3;
  for(int i=0;i<ncand;i++){ if(orbid[i]>=0) continue;
    for(int g=0;g<tot;g++){ Cand t=cands[i]; int gg=g; for(int k=0;k<NO;k++){int b=gg%3; gg/=3; for(int l=0;l<3;l++) t.X[k][l]=cands[i].X[k][(l+b)%3];}
      canon_rot(&t); int j=cand_find(&t); if(j<0){fprintf(stderr,"ORBIT MISSING\n");exit(3);} orbid[j]=i; } }
  /* order candidates: grouped by orbit (leader first since leader = min index) */
  order=malloc(ncand*sizeof(int)); for(int i=0;i<ncand;i++) order[i]=i;
  qsort(order,ncand,sizeof(int),cmp_order);
  for(int d=0;d<=NO;d++){ lists[d]=malloc(ncand*sizeof(int)); }
  for(int i=0;i<ncand;i++) lists[0][i]=order[i]; lsz[0]=ncand;
  clique(0);
  for(int d=0;d<=NO;d++) free(lists[d]);
  free(order); free(orbid); free(htab);
}

int main(int argc,char**argv){
  unsigned long prio = set_idle();
  N = argc>1?atoi(argv[1]):25; if(argc>3){PARTS=atoi(argv[2]);PART=atoi(argv[3]);} NO=(N-7)/3; K=N-1; L=N-3; SQ=(N+1)+L;
  fprintf(stderr,"N=%d NO=%d K=%d L=%d SQ=%d prio=0x%lx\n",N,NO,K,L,SQ,prio);
  gen_frow(0,0,0,0);
  /* sort rows lex decreasing so that search with increasing index = lex decreasing rows */
  for(int i=0;i<nfr;i++)for(int j=i+1;j<nfr;j++) if(fcmp(&frows[j],&frows[i])>0){FRow t=frows[i];frows[i]=frows[j];frows[j]=t;}
  fprintf(stderr,"fixed-row vectors: %d\n",nfr);
  search_block(0,0);
  fprintf(stderr,"blocks: %ld  candidates total: %ld  solutions: %ld\n",nblocks,totcand,nsol);
  return 0;
}
