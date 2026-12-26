/* blk3.c -- for a fixed frame (x_ts, |d_t|^2, d_t.d_t'), enumerate all 3x3 circulant blocks X_ts (length-3 non-negative integer vectors with sum x_ts).
   Conditions (in Z[Z3], row orbits t, t'):
     sum_s |X_ts|^2 = (2N-2) - |d_t|^2                         (row self inner product; the shift-1 autocorrelation follows from the frame)
     sum_s cc(X_ts, X_t's, k) = (N-3) - d_t.d_t'  (k = 0, 1, 2)  (t != t')
   cc(u, v, k) = sum_a u[a] v[(a+k) mod 3]. Row i of a circulant block is (u[(l-i) mod 3])_l, and rows i, i' have inner product cc(u, v, i - i').
   The column conditions and the fixed-row conditions follow from the frame conditions (trivial character) and H H^* = 26 I for the non-trivial character (square, so H^* H = 26 I). The output is fully re-checked in Python.
   Symmetry: rotation of column orbits (X_0s lexicographically minimal among its rotations), rotation of row orbits t >= 1 (X_t0 minimal among its rotations).
   Input (stdin): N r, x (r*r), |d_t|^2 (r), d_t.d_t' (r*r).
   Output: "SOL" + X_ts (r*r*3 numbers in the order t, s, a), and "DONE" at the end.
   Restart: argument 1 = first index of the row-0 candidates (default 0). Progress (row-0 index) on stderr. */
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
typedef unsigned char u8;
typedef unsigned long long u64;
#define MAXR 8
#define MAXV 24
#define MAXC 400
static u8 comp[MAXV + 1][MAXC][3]; static int ncomp[MAXV + 1]; static int iscan[MAXV + 1][MAXC]; static int sqv[MAXV + 1][MAXC];
static int N, r, x[MAXR][MAXR], dn[MAXR], dd[MAXR][MAXR];
static int T[MAXR], R[MAXR][MAXR];
typedef struct { u8 v[MAXR][3]; } Row;
static Row *L[MAXR]; static int nL[MAXR]; static long long capL = 1000000;
static u8 *SH[MAXR]; /* SH[t][i*3*24 + k*24 + s*3 + a] = L[t][i].v[s][(a + k) % 3] */
static u8 *FL[MAXR]; /* FL[t][i*24 + s*3 + a] = L[t][i].v[s][a] */
typedef struct { u64 key; int a; } Half;
static Half *H1; static long long capH = 2000000;
static inline int cc(const u8 *u, const u8 *v, int k){ return u[0] * v[k % 3] + u[1] * v[(1 + k) % 3] + u[2] * v[(2 + k) % 3]; }
static int cmpH(const void *a, const void *b){ u64 p = ((const Half*)a)->key, q = ((const Half*)b)->key; return p < q ? -1 : p > q; }
static Row row0; static long long nsol = 0, nrow0 = 0, nrow0all = 0, start0 = 0;
static int h; /* number of blocks in the first half */
/* enumeration of one half */
static Row tmpA[1];
static Row *HA; static long long nHA;
static Row *HB; static long long nHB;
static u64 *HBkey;
static int curt;
static u64 pack4(int a, int b, int c, int d){ return ((u64)(a + 512) << 30) | ((u64)(b + 512) << 20) | ((u64)(c + 512) << 10) | (u64)(d + 512); }
static void genhalf(int s, int s_end, Row *cur, Row *out, long long *nout, int canfirst){
  if (s == s_end){ if (*nout >= capH){ fprintf(stderr, "half overflow\n"); exit(2); } out[(*nout)++] = *cur; return; }
  int v = x[curt][s];
  for (int i = 0; i < ncomp[v]; i++){
    if (canfirst && s == 0 && !iscan[v][i]) continue;
    memcpy(cur->v[s], comp[v][i], 3);
    genhalf(s + 1, s_end, cur, out, nout, canfirst);
  }
}
static void keyof(const Row *p, int s0, int s1, int *k){
  int q = 0, c[3] = {0, 0, 0};
  for (int s = s0; s < s1; s++){ q += p->v[s][0] * p->v[s][0] + p->v[s][1] * p->v[s][1] + p->v[s][2] * p->v[s][2];
    for (int kk = 0; kk < 3; kk++) c[kk] += cc(row0.v[s], p->v[s], kk); }
  k[0] = q; k[1] = c[0]; k[2] = c[1]; k[3] = c[2];
}
static int cmpu64(const void *a, const void *b){ u64 p = *(const u64*)a, q = *(const u64*)b; return p < q ? -1 : p > q; }
static long long *ordB;
static u64 *keysB;
static int cmpidx(const void *a, const void *b){ u64 p = keysB[*(const long long*)a], q = keysB[*(const long long*)b]; return p < q ? -1 : p > q; }
static void buildL(int t){
  curt = t; nL[t] = 0;
  Row cur; memset(&cur, 0, sizeof cur);
  nHA = 0; genhalf(0, h, &cur, HA, &nHA, 1);
  nHB = 0; genhalf(h, r, &cur, HB, &nHB, 0);
  for (long long i = 0; i < nHB; i++){ int k[4]; keyof(&HB[i], h, r, k); keysB[i] = pack4(k[0], k[1], k[2], k[3]); ordB[i] = i; }
  qsort(ordB, nHB, sizeof(long long), cmpidx);
  for (long long i = 0; i < nHA; i++){
    int k[4]; keyof(&HA[i], 0, h, k);
    int need[4] = {T[t] - k[0], R[0][t] - k[1], R[0][t] - k[2], R[0][t] - k[3]};
    if (need[0] < 0 || need[1] < 0 || need[2] < 0 || need[3] < 0) continue;
    u64 key = pack4(need[0], need[1], need[2], need[3]);
    long long lo = 0, hi = nHB;
    while (lo < hi){ long long mid = (lo + hi) / 2; if (keysB[ordB[mid]] < key) lo = mid + 1; else hi = mid; }
    for (; lo < nHB && keysB[ordB[lo]] == key; lo++){
      if (nL[t] >= capL){ fprintf(stderr, "L overflow\n"); exit(2); }
      Row *o = &L[t][nL[t]++];
      memcpy(o->v, HA[i].v, sizeof(u8) * 3 * h);
      memcpy(o->v[h], HB[ordB[lo]].v[h], sizeof(u8) * 3 * (r - h));
    }
  }
}
static int compat(int t, int p, int t2, int q){
  const u8 *a = FL[t] + (long long)p * 24; const u8 *b = SH[t2] + (long long)q * 72;
  int R_ = R[t][t2];
  for (int k = 0; k < 3; k++){ int s_ = 0; const u8 *bb = b + k * 24; for (int i = 0; i < 24; i++) s_ += a[i] * bb[i]; if (s_ != R_) return 0; }
  return 1;
}
static void fill_flat(int t){
  for (int i = 0; i < nL[t]; i++){
    u8 *fl = FL[t] + (long long)i * 24; u8 *sh = SH[t] + (long long)i * 72;
    memset(fl, 0, 24); memset(sh, 0, 72);
    for (int s = 0; s < r; s++) for (int a = 0; a < 3; a++){
      fl[s * 3 + a] = L[t][i].v[s][a];
      for (int k = 0; k < 3; k++) sh[k * 24 + s * 3 + a] = L[t][i].v[s][(a + k) % 3];
    }
  }
}
/* matching: row orbits 1..r-1 one at a time, filtering the remaining candidates forward */
static int *cand[MAXR + 1][MAXR]; /* cand[depth][t] */
static int ncand[MAXR + 1][MAXR]; static long long capc[MAXR];
static int chosen[MAXR];
static int used[MAXR];
static void clique(int depth){
  /* depth = number of row orbits fixed + 1; choose the remaining row orbit with fewest candidates */
  if (depth == r){
    nsol++;
    printf("SOL");
    for (int s = 0; s < r; s++) for (int a = 0; a < 3; a++) printf(" %d", row0.v[s][a]);
    for (int t = 1; t < r; t++) for (int s = 0; s < r; s++) for (int a = 0; a < 3; a++) printf(" %d", L[t][chosen[t]].v[s][a]);
    printf("\n"); fflush(stdout);
    return;
  }
  int t = -1;
  for (int u = 1; u < r; u++) if (!used[u] && (t < 0 || ncand[depth][u] < ncand[depth][t])) t = u;
  used[t] = 1;
  for (int i = 0; i < ncand[depth][t]; i++){
    int p = cand[depth][t][i];
    chosen[t] = p;
    int dead = 0;
    for (int t2 = 1; t2 < r; t2++){
      if (used[t2]) continue;
      int k = 0;
      for (int j = 0; j < ncand[depth][t2]; j++){ int q = cand[depth][t2][j]; if (compat(t, p, t2, q)) cand[depth + 1][t2][k++] = q; }
      ncand[depth + 1][t2] = k; if (!k){ dead = 1; break; }
    }
    if (!dead) clique(depth + 1);
  }
  used[t] = 0;
}
static void genrow0(int s, int q){
  if (q > T[0]) return;
  if (s == r){
    if (q != T[0]) return;
    nrow0all++;
    if (nrow0all - 1 < start0) return;
    nrow0++;
    int dead = 0;
    for (int t = 1; t < r && !dead; t++){ buildL(t); if (nL[t] == 0) dead = 1; }
    if (getenv("BLKDBG")){ fprintf(stderr, "nL"); for (int t = 1; t < r; t++) fprintf(stderr, " %d", nL[t]); fprintf(stderr, " HA %lld HB %lld\n", nHA, nHB); }
    if (!dead){
      for (int t = 1; t < r; t++) fill_flat(t);
      for (int t = 1; t < r; t++){
        if (nL[t] > capc[t]){ capc[t] = nL[t]; for (int d = 1; d <= r; d++){ cand[d][t] = realloc(cand[d][t], sizeof(int) * capc[t]); if (!cand[d][t]){ fprintf(stderr, "malloc c\n"); exit(2); } } }
        ncand[1][t] = nL[t]; for (int i = 0; i < nL[t]; i++) cand[1][t][i] = i; }
      clique(1);
    }
    if ((nrow0all) % 100 == 0) fprintf(stderr, "row0 #%lld  sol %lld\n", nrow0all, nsol);
    printf("ROW0DONE %lld\n", nrow0all - 1); fflush(stdout);
    return;
  }
  int v = x[0][s];
  for (int i = 0; i < ncomp[v]; i++) if (iscan[v][i]){
    memcpy(row0.v[s], comp[v][i], 3);
    genrow0(s + 1, q + sqv[v][i]);
  }
}
int main(int argc, char **argv){
  unsigned long prio = set_idle();
  printf("priority class = 0x%lx\n", prio);
  if (argc > 1) start0 = atoll(argv[1]);
  if (scanf("%d %d", &N, &r) != 2) return 1;
  for (int t = 0; t < r; t++) for (int s = 0; s < r; s++) scanf("%d", &x[t][s]);
  for (int t = 0; t < r; t++) scanf("%d", &dn[t]);
  for (int t = 0; t < r; t++) for (int s = 0; s < r; s++) scanf("%d", &dd[t][s]);
  for (int v = 0; v <= MAXV; v++) for (int a = 0; a <= v; a++) for (int b = 0; a + b <= v; b++){
    int c = v - a - b; u8 *w = comp[v][ncomp[v]]; w[0] = a; w[1] = b; w[2] = c;
    int isc = 1; for (int k = 1; k < 3 && isc; k++){ for (int i = 0; i < 3; i++){ int z = w[(i + k) % 3]; if (z < w[i]){ isc = 0; break; } if (z > w[i]) break; } }
    iscan[v][ncomp[v]] = isc; sqv[v][ncomp[v]] = a * a + b * b + c * c; ncomp[v]++;
  }
  for (int t = 0; t < r; t++){ T[t] = 2 * N - 2 - dn[t]; for (int s = 0; s < r; s++) R[t][s] = N - 3 - dd[t][s]; }
  h = r / 2;
  HA = malloc(sizeof(Row) * capH); HB = malloc(sizeof(Row) * capH); keysB = malloc(sizeof(u64) * capH); ordB = malloc(sizeof(long long) * capH);
  for (int t = 1; t < r; t++){ L[t] = malloc(sizeof(Row) * capL); FL[t] = malloc(24 * capL); SH[t] = malloc(72 * capL); if (!L[t] || !FL[t] || !SH[t]){ fprintf(stderr, "malloc L\n"); return 2; } }
  if (!HA || !HB || !keysB || !ordB){ fprintf(stderr, "malloc\n"); return 2; }
  genrow0(0, 0);
  printf("row0 candidates %lld (from %lld)  solutions %lld\nDONE\n", nrow0, start0, nsol);
  return 0;
}
