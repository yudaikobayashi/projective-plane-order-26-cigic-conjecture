/* zj.c : solve the fixed-row subproblem and the fixed-column subproblem together, linked by the shared 7 x 7 fixed block (row-side-only inputs use the same format).
   "line" = fixed row or fixed column (side 0 / 1). A cell has one or two "roles" (line, group, neg):
     wing cell (fixed row x column 3-cycle group, or fixed column x row 3-cycle group): one role, group of typ 1.
     fixed-block cell (u, f): two roles = (row u, group "fixed column f") and (column f, group "fixed row u", neg). Both groups have typ 0; choices are alpha-invariant subsets.
   Condition: for each pair of lines x >= y on the same side, the count per class (alpha-orbit, and 0) equals T. Group g contributes, when both x and y have a role in g,
     typ 1: 1 to the class of (p - q) (3 to class 0 if p = q); typ 0: 1 when p - q is the class representative (1 to class 0 if p = q). For a neg role, q - p.
   Forward checking (class counts packed 7 bits each into 64 bits), cell with fewest choices first.
   Symmetry: per group E x| <alpha> (groups of typ 1, x -> alpha^i x + t) and automorphisms Gamma of E (from the input; only those preserving T are used).
     At a branching node compute Stab(P), the symmetries preserving every cell of the current partial assignment P as a set, and keep only the smallest choice in each Stab(P)-orbit.
     Elements of Stab(P) map solutions extending P to solutions extending P, so a solution below a dropped choice is the image of one below a kept choice.
   Input (genj.py write_j): name / nE / sub table / alpha / NL / side[NL] / G / typ[G] / NC / per cell "a nrole (line group neg)*" / T[NL][NL][nE] / NS / permutations
   usage: zj.exe in maxsol nodelimit [solfile|-]     maxsol < 0: Knuth estimate (of the tree with symmetry breaking)
     environment: ZJ_PIECE ZJ_NPIECES ZJ_LEVEL (pieces: nodes at branching level LEVEL, piece = hash mod NPIECES), ZJ_FIRST (wing searched first), ZJ_TIE, ZJ_ORDER (search order),
               ZJ_NOGRP=1 (no per-group alpha rotation), ZJ_NOGLOB=1 (no Gamma), ZJ_SEED, ZJ_BLOCKFIRST=1 (place the whole fixed block first)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <windows.h>
#else
#include <unistd.h>
#endif
typedef unsigned long long u64;
#define MAXE 25
#define MAXL 16
#define MAXG 32
#define MAXC 256
#define MAXA 6
#define FB 7
static int nE, sub_[MAXE][MAXE], add_[MAXE][MAXE], alph[MAXE], apow[3][MAXE], NL, side[MAXL], G, typ[MAXG];
static int ncls, cls[MAXE], rep[MAXE];
static u64 H, Ucyc[MAXE][MAXE], Ufix[MAXE][MAXE];
static u64 S[MAXL][MAXL];
static int NS = 0, SG[64][MAXE], sgid = 0;
static char name[256];

typedef struct { int n, a, t; int *el; unsigned *mask; u64 *self; int *canon; int nrep, *reps; int hsz, *htab; } OT;
static OT ot[2][MAXA + 1]; static int othave[2][MAXA + 1];

static int NC, ca[MAXC], nrole[MAXC], rl[MAXC][2], rg[MAXC][2], rneg[MAXC][2], ctyp[MAXC]; static OT *co[MAXC];
static int *permF[MAXC], aliveF[MAXC], *permR[MAXC], aliveR[MAXC];
static int isplaced[MAXC], choice[MAXC];
static int gplaced[MAXG], gn[MAXG], gm[MAXG][MAXL], gml[MAXG][MAXL], gneg[MAXG];
static u64 Wlo[MAXL][MAXG][MAXE], Whi[MAXL][MAXG][MAXE];
static unsigned curmask[MAXC];

static long long nodes = 0, nodelimit, maxsol, nsol = 0, depthcnt[MAXC + 2], symcut = 0;
static int undecided = 0, nogrp = 0, noglob = 0, blockfirst = -1;
/* decomposition: once all fixed-block cells are placed, the row wing and the column wing are independent (no shared condition); for existence, solve one side at a time */
/* the piece number is a hash of the choices up to branching level splitlevel (independent of the search order). The second wing is not split into pieces */
static u64 phash = 1469598103934665603ULL; static int splitoff = 0;
static inline u64 hmix(u64 h, int k, int o) { h ^= (u64)(k * 65536 + o + 1); h *= 1099511628211ULL; h ^= h >> 29; return h; }
static int corder[MAXC], oseed = 0, tie = 0, lplaced[MAXL];
static inline int tscore(int k) { int a = 0, b = 0; for (int r = 0; r < nrole[k]; r++) { a += lplaced[rl[k][r]]; b += gplaced[rg[k][r]]; }
    switch (tie) { case 1: return a; case 2: return b; case 3: return a + b; case 4: return -a; case 5: return -b; case 6: return -a - b; case 7: return ca[k]; case 8: return -ca[k]; case 9: return 16 * b + a; case 10: return 16 * a + b; case 11: return 16 * b - a; case 12: return 16 * a - b; default: return 0; } }
static int decomp = -1, curside = -1, sidefound = 0, firstside = 0, cside[MAXC], nblk_unplaced = 0, solsave[MAXC], nside[2];
static long long ncomp = 0, ncomp_ok0 = 0;
static int piece = -1, blevel = 0, splitlevel = 2, npieces = 1; static long long lvlcount = 0;
static int probe = 0; static double pw = 1, est[MAXC + 2]; static u64 rs = 88172645463325252ULL;
static u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static FILE *solf = NULL;

static inline int fits(u64 s, u64 d) { return (((s | H) - d) & H) == H; }

static int ot_find(const OT *t, unsigned m) {
    int h = (int)((m * 2654435761u) % (unsigned)t->hsz);
    while (t->htab[h] >= 0) { if (t->mask[t->htab[h]] == m) return t->htab[h]; h++; if (h == t->hsz) h = 0; }
    return -1;
}
static unsigned mapmask(unsigned m, const int *s, int i, int tr) {  /* x -> α^i(s(x)) + tr */
    unsigned r = 0;
    while (m) { int e = __builtin_ctz(m); m &= m - 1; r |= 1u << add_[apow[i][s[e]]][tr]; }
    return r;
}
static void build_ot(int t, int a) {
    OT *o = &ot[t][a]; if (othave[t][a]) return; othave[t][a] = 1;
    o->a = a; o->t = t;
    int cap = 16, n = 0; int *el = malloc(sizeof(int) * cap * (a ? a : 1));
    int c[MAXA + 1]; for (int i = 0; i < a; i++) c[i] = i;
    if (a <= nE) for (;;) {
        unsigned m = 0; for (int i = 0; i < a; i++) m |= 1u << c[i];
        int ok = 1;
        if (t == 0) { unsigned am = 0; for (int i = 0; i < a; i++) am |= 1u << alph[c[i]]; ok = (am == m); }
        if (ok) { if (n == cap) { cap *= 2; el = realloc(el, sizeof(int) * cap * (a ? a : 1)); } memcpy(el + n * a, c, sizeof(int) * a); n++; }
        int i = a - 1; while (i >= 0 && c[i] == nE - a + i) i--;
        if (i < 0) break;
        c[i]++; for (int j = i + 1; j < a; j++) c[j] = c[j - 1] + 1;
    }
    o->n = n; o->el = el; o->mask = malloc(sizeof(unsigned) * (n + 1)); o->self = malloc(sizeof(u64) * (n + 1));
    o->hsz = 4 * n + 7; o->htab = malloc(sizeof(int) * o->hsz); for (int i = 0; i < o->hsz; i++) o->htab[i] = -1;
    for (int x = 0; x < n; x++) {
        unsigned m = 0; u64 d = 0; const int *K = el + x * a;
        for (int i = 0; i < a; i++) { m |= 1u << K[i]; for (int j = 0; j < a; j++) if (i != j) d += t ? Ucyc[K[i]][K[j]] : Ufix[K[i]][K[j]]; }
        o->mask[x] = m; o->self[x] = d;
        int h = (int)((m * 2654435761u) % (unsigned)o->hsz); while (o->htab[h] >= 0) { h++; if (h == o->hsz) h = 0; } o->htab[h] = x;
    }
    o->canon = malloc(sizeof(int) * (n + 1)); o->reps = malloc(sizeof(int) * (n + 1)); o->nrep = 0;
    for (int x = 0; x < n; x++) {
        int best = x;
        if (t == 1) for (int i = 0; i < (nogrp ? 1 : 3); i++) for (int tr = 0; tr < nE; tr++) {
            int y = ot_find(o, mapmask(o->mask[x], SG[sgid], i, tr));
            if (y < 0) { fprintf(stderr, "BUG canon\n"); exit(3); }
            if (y < best) best = y;
        }
        o->canon[x] = best; if (best == x) o->reps[o->nrep++] = x;
    }
}

static int test(int k, int o) {
    int a = ca[k]; const OT *t = co[k]; const int *K = t->el + o * a;
    for (int r = 0; r < nrole[k]; r++) {
        int l = rl[k][r], g = rg[k][r];
        if (!fits(S[l][l], t->self[o])) return 0;
        if (!gplaced[g]) continue;
        for (int x = 0; x < gn[g]; x++) {
            int kv = gm[g][x]; if (!isplaced[kv]) continue;
            int v = gml[g][x]; u64 d = 0;
            if (v < l) { const u64 *W = Wlo[v][g]; for (int i = 0; i < a; i++) d += W[K[i]]; if (!fits(S[l][v], d)) return 0; }
            else { const u64 *W = Whi[v][g]; for (int i = 0; i < a; i++) d += W[K[i]]; if (!fits(S[v][l], d)) return 0; }
        }
    }
    return 1;
}
static void apply(int k, int o, int sgn) {   /* called with isplaced[k] == 0 */
    int a = ca[k]; const OT *t = co[k]; const int *K = t->el + o * a;
    for (int r = 0; r < nrole[k]; r++) {
        int l = rl[k][r], g = rg[k][r];
        if (sgn > 0) S[l][l] -= t->self[o]; else S[l][l] += t->self[o];
        for (int x = 0; x < gn[g]; x++) {
            int kv = gm[g][x]; if (!isplaced[kv]) continue;
            int v = gml[g][x]; u64 d = 0;
            if (v < l) { const u64 *W = Wlo[v][g]; for (int i = 0; i < a; i++) d += W[K[i]]; if (sgn > 0) S[l][v] -= d; else S[l][v] += d; }
            else { const u64 *W = Whi[v][g]; for (int i = 0; i < a; i++) d += W[K[i]]; if (sgn > 0) S[v][l] -= d; else S[v][l] += d; }
        }
        if (sgn > 0) {
            u64 (*U)[MAXE] = typ[g] ? Ucyc : Ufix; int ng = rneg[k][r];
            for (int p = 0; p < nE; p++) { u64 x = 0, y = 0; for (int j = 0; j < a; j++) { x += U[p][K[j]]; y += U[K[j]][p]; }
                if (!ng) { Wlo[l][g][p] = x; Whi[l][g][p] = y; } else { Wlo[l][g][p] = y; Whi[l][g][p] = x; } }
        }
    }
}

static int grp_ok(int g, const int *s, int i, int tr) {
    for (int x = 0; x < gn[g]; x++) { int kv = gm[g][x]; if (!isplaced[kv]) continue; if (mapmask(curmask[kv], s, i, tr) != curmask[kv]) return 0; }
    return 1;
}
static int grp_maps(int g, const int *s, int *out, int first_only) {
    int n = 0, k1 = -1;
    for (int x = 0; x < gn[g]; x++) { int kv = gm[g][x]; if (isplaced[kv]) { k1 = kv; break; } }
    unsigned m1 = curmask[k1]; int p0 = __builtin_ctz(m1);
    for (int i = 0; i < (nogrp ? 1 : 3); i++) {
        int sp = apow[i][s[p0]];
        unsigned mm = m1;
        while (mm) { int q = __builtin_ctz(mm); mm &= mm - 1; int tr = sub_[q][sp];
            if (grp_ok(g, s, i, tr)) { out[n++] = i * nE + tr; if (first_only) return n; } }
    }
    return n;
}
static int sigma_usable(int si) {
    const int *s = SG[si];
    for (int k = 0; k < NC; k++) if (isplaced[k] && ctyp[k] == 0) { if (mapmask(curmask[k], s, 0, 0) != curmask[k]) return 0; }
    int tmp[32];
    for (int g = 0; g < G; g++) if (typ[g] && gplaced[g]) { if (!grp_maps(g, s, tmp, 1)) return 0; }
    return 1;
}

static void place_and_recurse(int k, int o, int depth, const int *us, int nus);

static void dfs(int depth, const int *us0, int nus0) {
    if (undecided) return;
    nodes++; depthcnt[depth]++; if (probe) est[depth] += pw;
    if (nodelimit > 0 && nodes > nodelimit) { undecided = 1; return; }
    int savedF[MAXC], savedR[MAXC];
    memcpy(savedF, aliveF, sizeof(int) * NC); memcpy(savedR, aliveR, sizeof(int) * NC);
    int best = -1, bestn = 1 << 30, bestb = 0, done = 1, bests = 0;
    for (int kk = 0; kk < NC; kk++) {
        int k = corder[kk];
        if (isplaced[k]) continue;
        if (curside >= 0 && cside[k] != curside) continue;
        done = 0;
        int touched = (ctyp[k] == 0) || gplaced[rg[k][0]];
        int *P = touched ? permF[k] : permR[k]; int n = touched ? aliveF[k] : aliveR[k], w = 0;
        for (int i = 0; i < n; i++) if (test(k, P[i])) { int t = P[w]; P[w] = P[i]; P[i] = t; w++; }
        if (touched) aliveF[k] = w; else aliveR[k] = w;
        if (w == 0) { bestn = 0; best = k; break; }
        int isb = blockfirst && ctyp[k] == 0;
        int sc = tie ? tscore(k) : 0;
        if (best < 0 || (isb > bestb) || (isb == bestb && (w < bestn || (w == bestn && sc > bests))) || (w == 1 && bestn > 1)) { if (!(bestn == 1 && w > 1)) { bestn = w; best = k; bestb = isb; bests = sc; } }
    }
    if (done && curside >= 0) {
        for (int x = 0; x < NL; x++) for (int y = 0; y <= x; y++) if (side[x] == curside && side[y] == curside && S[x][y]) { fprintf(stderr, "BUG: side leaf slack nonzero\n"); exit(2); }
        for (int k = 0; k < NC; k++) if (cside[k] == curside) solsave[k] = choice[k];
        sidefound = 1;
    } else if (!done && bestn > 0 && decomp && curside < 0 && nblk_unplaced == 0) {
        /* split into components. Stab preserves the whole current assignment (including cells already placed on the other side), so it is a subgroup of the symmetry group of the one-sided problem */
        ncomp++;
        curside = firstside; sidefound = 0; dfs(depth, us0, nus0);
        int ok0 = sidefound, ok1 = 0;
        if (ok0 && !probe && !undecided) { ncomp_ok0++; curside = 1 - firstside; sidefound = 0; splitoff++; dfs(depth, us0, nus0); splitoff--; ok1 = sidefound; }
        curside = -1; sidefound = 0;
        if (ok0 && ok1) {
            nsol++;
            if (solf) { for (int k = 0; k < NC; k++) { fprintf(solf, "%d", k); const int *K = co[k]->el + (isplaced[k] ? choice[k] : solsave[k]) * ca[k]; for (int i = 0; i < ca[k]; i++) fprintf(solf, " %d", K[i]); fprintf(solf, " ; "); } fprintf(solf, "\n"); fflush(solf); }
            if (maxsol > 0 && nsol >= maxsol) undecided = 2;
        }
    } else if (done) {
        for (int x = 0; x < NL; x++) for (int y = 0; y <= x; y++) if (side[x] == side[y] && S[x][y]) { fprintf(stderr, "BUG: leaf slack nonzero\n"); exit(2); }
        nsol++;
        if (solf) { for (int k = 0; k < NC; k++) { fprintf(solf, "%d", k); const int *K = co[k]->el + choice[k] * ca[k]; for (int i = 0; i < ca[k]; i++) fprintf(solf, " %d", K[i]); fprintf(solf, " ; "); } fprintf(solf, "\n"); fflush(solf); }
        if (maxsol > 0 && nsol >= maxsol) undecided = 2;
    } else if (bestn > 0) {
        int k = best, g = rg[k][0], touched = (ctyp[k] == 0) || gplaced[g];
        int n = touched ? aliveF[k] : aliveR[k];
        int *lst = malloc(sizeof(int) * n);
        memcpy(lst, touched ? permF[k] : permR[k], sizeof(int) * n);
        int us[64], nus = 0;
        for (int j = 0; j < nus0; j++) if (us0[j] == sgid || sigma_usable(us0[j])) us[nus++] = us0[j];
        if (n >= 2) {
            const OT *t = co[k];
            int w = 0;
            if (ctyp[k] == 0) {
                for (int i = 0; i < n; i++) { int o = lst[i], keep = 1;
                    for (int j = 0; j < nus && keep; j++) { if (us[j] == sgid) continue; int im = ot_find(t, mapmask(t->mask[o], SG[us[j]], 0, 0)); if (im < 0) { fprintf(stderr, "BUG img\n"); exit(3); } if (im < o) keep = 0; }
                    if (keep) lst[w++] = o; else symcut++; }
                n = w;
            } else if (!gplaced[g]) {
                if (nus > 1) {
                    for (int i = 0; i < n; i++) { int o = lst[i], keep = 1;
                        for (int j = 0; j < nus && keep; j++) { if (us[j] == sgid) continue; int im = ot_find(t, mapmask(t->mask[o], SG[us[j]], 0, 0)); if (im < 0) { fprintf(stderr, "BUG img\n"); exit(3); } if (t->canon[im] < o) keep = 0; }
                        if (keep) lst[w++] = o; else symcut++; }
                    n = w;
                }
            } else {
                int ms[64 * 32], sgi[64 * 32], nm = 0;
                for (int j = 0; j < nus; j++) { int tmp[32]; int c = grp_maps(g, SG[us[j]], tmp, 0); for (int x = 0; x < c; x++) { if (us[j] == sgid && tmp[x] == 0) continue; ms[nm] = tmp[x]; sgi[nm] = us[j]; nm++; } }
                if (nm) {
                    for (int i = 0; i < n; i++) { int o = lst[i], keep = 1;
                        for (int j = 0; j < nm && keep; j++) { int im = ot_find(t, mapmask(t->mask[o], SG[sgi[j]], ms[j] / nE, ms[j] % nE)); if (im < 0) { fprintf(stderr, "BUG img\n"); exit(3); } if (im < o) keep = 0; }
                        if (keep) lst[w++] = o; else symcut++; }
                    n = w;
                }
            }
        }
        if (piece >= 0 && n >= 2 && blevel < splitlevel && !splitoff) {
            blevel++; u64 h0 = phash;
            for (int i = 0; i < n && !undecided && !sidefound; i++) {
                phash = hmix(h0, k, lst[i]);
                if (blevel == splitlevel) { lvlcount++; if ((int)(phash % (u64)npieces) != piece) continue; }
                place_and_recurse(k, lst[i], depth + 1, us, nus);
            }
            phash = h0; blevel--;
        } else if (probe) { if (n > 0) { double pw0 = pw; pw *= n; place_and_recurse(k, lst[rnd() % n], depth + 1, us, nus); pw = pw0; } }
        else for (int i = 0; i < n && !undecided && !sidefound; i++) place_and_recurse(k, lst[i], depth + 1, us, nus);
        free(lst);
    }
    memcpy(aliveF, savedF, sizeof(int) * NC); memcpy(aliveR, savedR, sizeof(int) * NC);
}

static void place_and_recurse(int k, int o, int depth, const int *us, int nus) {
    apply(k, o, +1);
    isplaced[k] = 1; choice[k] = o; curmask[k] = co[k]->mask[o]; for (int r = 0; r < nrole[k]; r++) gplaced[rg[k][r]]++;
    if (cside[k] < 0) nblk_unplaced--;
    for (int r = 0; r < nrole[k]; r++) lplaced[rl[k][r]]++;
    dfs(depth, us, nus);
    for (int r = 0; r < nrole[k]; r++) lplaced[rl[k][r]]--;
    if (cside[k] < 0) nblk_unplaced++;
    for (int r = 0; r < nrole[k]; r++) gplaced[rg[k][r]]--; isplaced[k] = 0;
    apply(k, o, -1);
}

int main(int argc, char **argv) {
#ifdef _WIN32
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    unsigned long pc = GetPriorityClass(GetCurrentProcess());
#else
    if (nice(19) == -1) {} unsigned long pc = 0;
#endif
    if (getenv("ZJ_PIECE")) piece = atoi(getenv("ZJ_PIECE"));
    if (getenv("ZJ_NPIECES")) npieces = atoi(getenv("ZJ_NPIECES"));
    if (getenv("ZJ_LEVEL")) splitlevel = atoi(getenv("ZJ_LEVEL"));
    if (getenv("ZJ_NOGRP")) nogrp = atoi(getenv("ZJ_NOGRP"));
    if (getenv("ZJ_NOGLOB")) noglob = atoi(getenv("ZJ_NOGLOB"));
    if (getenv("ZJ_BLOCKFIRST")) blockfirst = atoi(getenv("ZJ_BLOCKFIRST"));
    if (getenv("ZJ_ORDER")) oseed = atoi(getenv("ZJ_ORDER"));
    if (getenv("ZJ_TIE")) tie = atoi(getenv("ZJ_TIE"));
    if (getenv("ZJ_DECOMP")) decomp = atoi(getenv("ZJ_DECOMP"));
    if (getenv("ZJ_FIRST")) firstside = atoi(getenv("ZJ_FIRST")) ? 1 : 0;
    if (getenv("ZJ_SEED")) { rs ^= (u64)atoll(getenv("ZJ_SEED")) * 0x9E3779B97F4A7C15ULL; if (!rs) rs = 1; }
    if (argc < 4) { fprintf(stderr, "usage: zj in maxsol nodelimit [solfile]\n"); return 1; }
    FILE *f = fopen(argv[1], "r"); if (!f) { fprintf(stderr, "no input\n"); return 1; }
    maxsol = atoll(argv[2]); nodelimit = atoll(argv[3]);
    if (argc >= 5 && strcmp(argv[4], "-")) solf = fopen(argv[4], "w");
    if (fscanf(f, "%255s", name) != 1) return 1;
    fscanf(f, "%d", &nE); if (nE > MAXE) return 1;
    for (int i = 0; i < nE; i++) for (int j = 0; j < nE; j++) fscanf(f, "%d", &sub_[i][j]);
    for (int p = 0; p < nE; p++) for (int q = 0; q < nE; q++) add_[sub_[p][q]][q] = p;
    for (int i = 0; i < nE; i++) fscanf(f, "%d", &alph[i]);
    for (int e = 0; e < nE; e++) { apow[0][e] = e; apow[1][e] = alph[e]; apow[2][e] = alph[alph[e]]; if (alph[alph[alph[e]]] != e) { fprintf(stderr, "alpha order\n"); return 1; } }
    for (int e = 0; e < nE; e++) cls[e] = -1;
    ncls = 0;
    for (int e = 1; e < nE; e++) if (cls[e] < 0) { if (alph[e] == e) { fprintf(stderr, "alpha fixed point\n"); return 1; } cls[e] = cls[alph[e]] = cls[alph[alph[e]]] = ncls; rep[ncls] = e; ncls++; }
    if (ncls > 8 || alph[0] != 0) { fprintf(stderr, "ncls\n"); return 1; }
    H = 0; for (int c = 0; c <= ncls; c++) H |= (u64)64 << (FB * c);
    for (int p = 0; p < nE; p++) for (int q = 0; q < nE; q++) {
        int d = sub_[p][q];
        if (d == 0) { Ucyc[p][q] = (u64)3 << (FB * ncls); Ufix[p][q] = (u64)1 << (FB * ncls); }
        else { Ucyc[p][q] = (u64)1 << (FB * cls[d]); Ufix[p][q] = (d == rep[cls[d]]) ? (u64)1 << (FB * cls[d]) : 0; }
    }
    fscanf(f, "%d", &NL); if (NL > MAXL) return 1;
    for (int l = 0; l < NL; l++) fscanf(f, "%d", &side[l]);
    fscanf(f, "%d", &G); if (G > MAXG) return 1;
    for (int g = 0; g < G; g++) { fscanf(f, "%d", &typ[g]); gn[g] = 0; gneg[g] = -1; }
    fscanf(f, "%d", &NC); if (NC > MAXC) return 1;
    static int cnt[MAXL][MAXG];
    for (int k = 0; k < NC; k++) {
        fscanf(f, "%d %d", &ca[k], &nrole[k]); if (ca[k] > MAXA || ca[k] < 1 || nrole[k] < 1 || nrole[k] > 2) { fprintf(stderr, "cell\n"); return 1; }
        for (int r = 0; r < nrole[k]; r++) {
            fscanf(f, "%d %d %d", &rl[k][r], &rg[k][r], &rneg[k][r]);
            int g = rg[k][r], l = rl[k][r];
            if (r == 0) ctyp[k] = typ[g]; else if (typ[g] != 0 || ctyp[k] != 0) { fprintf(stderr, "2 roles must be fixed type\n"); return 1; }
            if (gneg[g] < 0) gneg[g] = rneg[k][r]; else if (gneg[g] != rneg[k][r]) { fprintf(stderr, "neg mismatch in group\n"); return 1; }
            for (int x = 0; x < gn[g]; x++) if (side[gml[g][x]] != side[l] || gml[g][x] == l) { fprintf(stderr, "group lines\n"); return 1; }
            gm[g][gn[g]] = k; gml[g][gn[g]] = l; gn[g]++; cnt[l][g] = ca[k];
        }
    }
    static int T[MAXL][MAXL][MAXE];
    for (int x = 0; x < NL; x++) for (int y = 0; y < NL; y++) for (int e = 0; e < nE; e++) fscanf(f, "%d", &T[x][y][e]);
    for (int x = 0; x < NL; x++) for (int y = 0; y <= x; y++) {
        S[x][y] = 0; if (side[x] != side[y]) continue;
        u64 s = 0; long tot = 0;
        for (int e = 1; e < nE; e++) { if (T[x][y][e] != T[x][y][alph[e]]) { fprintf(stderr, "T not alpha-invariant\n"); return 1; } }
        for (int c = 0; c < ncls; c++) { int t = T[x][y][rep[c]]; if (t > 63 || t < 0) { fprintf(stderr, "T too big\n"); return 1; } s |= (u64)t << (FB * c); tot += 3 * t; }
        if (x != y) { int t = T[x][y][0]; if (t > 63 || t < 0) { fprintf(stderr, "T0 too big\n"); return 1; } s |= (u64)t << (FB * ncls); tot += t; }
        else { long sa = 0; for (int g = 0; g < G; g++) sa += (typ[g] ? 3 : 1) * cnt[x][g]; if (sa != T[x][x][0]) { printf("RESULT %s contradiction 0 nodes 0 (diagonal count mismatch line %d)\n", name, x); return 0; } }
        long want = 0; for (int g = 0; g < G; g++) want += (typ[g] ? 3 : 1) * (cnt[x][g] * cnt[y][g] - (x == y ? cnt[x][g] : 0));
        if (want != tot) { printf("RESULT %s contradiction 0 nodes 0 (count mismatch pair %d %d: %ld vs %ld)\n", name, x, y, want, tot); return 0; }
        S[x][y] = s;
    }
    if (fscanf(f, "%d", &NS) != 1) NS = 0;
    for (int gi = 0; gi < NS; gi++) for (int e = 0; e < nE; e++) fscanf(f, "%d", &SG[gi][e]);
    fclose(f);
    { int keep = 0, haveid = 0;
      for (int gi = 0; gi < NS; gi++) {
          int isid = 1; for (int e = 0; e < nE; e++) if (SG[gi][e] != e) isid = 0;
          int ok = 1;
          for (int x = 0; x < NL && ok; x++) for (int y = 0; y <= x && ok; y++) if (side[x] == side[y]) for (int e = 0; e < nE && ok; e++) if (T[x][y][SG[gi][e]] != T[x][y][e]) ok = 0;
          for (int e = 0; e < nE && ok; e++) { int a1 = SG[gi][alph[e]]; if (a1 != alph[SG[gi][e]] && a1 != alph[alph[SG[gi][e]]]) ok = 0; }
          for (int p = 0; p < nE && ok; p++) for (int q = 0; q < nE && ok; q++) if (SG[gi][sub_[p][q]] != sub_[SG[gi][p]][SG[gi][q]]) ok = 0;
          if (noglob && !isid) ok = 0;
          if (ok) { memmove(SG[keep], SG[gi], sizeof(int) * MAXE); if (isid) { haveid = 1; sgid = keep; } keep++; }
      }
      if (!haveid) { for (int e = 0; e < nE; e++) SG[keep][e] = e; sgid = keep; keep++; }
      NS = keep; }
    nside[0] = nside[1] = 0;
    for (int k = 0; k < NC; k++) { cside[k] = (nrole[k] == 2) ? -1 : side[rl[k][0]]; if (cside[k] < 0) nblk_unplaced++; else nside[cside[k]]++; }
    { int two = 0; for (int l = 0; l < NL; l++) if (side[l]) two = 1;
      if (!two) { decomp = 0; for (int k = 0; k < NC; k++) cside[k] = 0; nblk_unplaced = 0; }   /* row-side-only input: no decomposition */
      else if (decomp < 0) decomp = (maxsol != 0);
      if (blockfirst < 0) blockfirst = decomp; }
    for (int k = 0; k < NC; k++) {
        build_ot(ctyp[k], ca[k]); co[k] = &ot[ctyp[k]][ca[k]];
        int n = co[k]->n;
        permF[k] = malloc(sizeof(int) * (n + 1)); for (int i = 0; i < n; i++) permF[k][i] = i; aliveF[k] = n;
        permR[k] = malloc(sizeof(int) * (co[k]->nrep + 1)); memcpy(permR[k], co[k]->reps, sizeof(int) * co[k]->nrep); aliveR[k] = co[k]->nrep;
    }
    /* order in which cells are examined (ties: the one examined first). ZJ_ORDER = s > 0: random permutation */
    for (int k = 0; k < NC; k++) corder[k] = k;
    if (oseed > 0) { u64 r = 0x9E3779B97F4A7C15ULL * (u64)oseed + 12345; for (int k = NC - 1; k > 0; k--) { r ^= r << 13; r ^= r >> 7; r ^= r << 17; int j = (int)(r % (u64)(k + 1)); int t = corder[k]; corder[k] = corder[j]; corder[j] = t; } }
    clock_t t0 = clock();
    int us[64], nus = 0; for (int gi = 0; gi < NS; gi++) us[nus++] = gi;
    if (maxsol < 0) {
        probe = 1; int np = (int)(-maxsol);
        for (int i = 0; i < np; i++) dfs(0, us, nus);
        double tot = 0; printf("PROBE %s probes %d est_nodes_per_depth", name, np);
        for (int k = 0; k <= NC + 1; k++) { tot += est[k] / np; printf(" %.2g", est[k] / np); }
        printf(" total %.3g nodes_used %lld time %.1f priority 0x%lx sym %d nogrp %d cells %d decomp %d first %d blockfirst %d order %d tie %d comp %.3g\n", tot, nodes, (double)(clock() - t0) / CLOCKS_PER_SEC, pc, NS, nogrp, NC, decomp, firstside, blockfirst, oseed, tie, (double)ncomp / np);
        return 0;
    }
    dfs(0, us, nus);
    double tm = (double)(clock() - t0) / CLOCKS_PER_SEC;
    const char *st = (undecided == 1) ? "undecided" : (nsol > 0 ? "found" : "contradiction");
    printf("RESULT %s %s %lld nodes %lld time %.2f priority 0x%lx sym %d nogrp %d symcut %lld piece %d of %d level %d split %lld cells %d decomp %d first %d blockfirst %d order %d tie %d comp %lld comp_ok0 %lld depth",
           name, st, nsol, nodes, tm, pc, NS, nogrp, symcut, piece, npieces, splitlevel, lvlcount, NC, decomp, firstside, blockfirst, oseed, tie, ncomp, ncomp_ok0);
    int last = 0; for (int k = 0; k <= NC + 1; k++) if (depthcnt[k]) last = k;
    for (int k = 0; k <= last; k++) printf(" %lld", depthcnt[k]);
    printf("\n");
    if (solf) fclose(solf);
    return 0;
}
