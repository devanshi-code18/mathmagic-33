// mm.c - Math Magic #33 (noisy tournaments), M5 tools.
// State: d[p] = net wins of PI[p] over PJ[p] (p over pairs i<j). Leaf numerators are exact integers:
//   R: max_s 2^{(N+S_s)/2};  W: max_x sum_{s: top x} 2^{(N+S_s)/2};  value = sum_leaves / (K! 3^N).
// Modes: exact DP, restricted-action DP (lower bound, real strategy), depth-D DP + frontier volume bound (upper bound).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
#ifndef TLS
#define TLS
#endif

static int K, NP, N, KIND;      // KIND 0 = R (ranking), 1 = W (winner)
static int PI[45], PJ[45], PID[10][10];
static int MODE;                // 0 exact, 1 restricted, 2 bound
static int RM = 99;             // restricted: number of top candidates
static int DEPTH = 0;           // bound: exact depth before frontier bound
static int RESTRICT_FROM = 0;   // restricted mode applies only at depth >= this

static void init_pairs(void) {
  int p = 0;
  for (int i = 0; i < K; i++)
    for (int j = i + 1; j < K; j++) { PI[p] = i; PJ[p] = j; PID[i][j] = PID[j][i] = p; p++; }
  NP = p;
}
static inline void tomat(const int8_t *d, int M[10][10]) {
  for (int i = 0; i < K; i++) M[i][i] = 0;
  for (int p = 0; p < NP; p++) { M[PI[p]][PJ[p]] = d[p]; M[PJ[p]][PI[p]] = -d[p]; }
}

/* ---------------- canonical form (individualization-refinement, twin pruning) ---------------- */
static TLS int CM[10][10];
static TLS uint8_t BKEY[48];
static TLS int BPERM[10], HAVEB;

static int sigcmp(const int *a, const int *b, int n) {
  for (int i = 0; i < n; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
  return 0;
}
static void refine(int *col) {
  int nold = -1;
  for (;;) {
    int sig[10][10];
    for (int v = 0; v < K; v++) {
      int *s = sig[v], n = 0;
      s[0] = col[v];
      int tmp[10];
      for (int u = 0; u < K; u++) if (u != v) tmp[n++] = col[u] * 128 + (CM[v][u] + 64);
      for (int a = 1; a < n; a++) { int x = tmp[a], b = a - 1; while (b >= 0 && tmp[b] > x) { tmp[b + 1] = tmp[b]; b--; } tmp[b + 1] = x; }
      for (int a = 0; a < n; a++) s[1 + a] = tmp[a];
    }
    int ord[10];
    for (int v = 0; v < K; v++) ord[v] = v;
    for (int a = 1; a < K; a++) { int x = ord[a], b = a - 1; while (b >= 0 && sigcmp(sig[ord[b]], sig[x], K) > 0) { ord[b + 1] = ord[b]; b--; } ord[b + 1] = x; }
    int nc[10]; nc[ord[0]] = 0; int ncol = 1;
    for (int a = 1; a < K; a++) { int df = sigcmp(sig[ord[a - 1]], sig[ord[a]], K) != 0; nc[ord[a]] = nc[ord[a - 1]] + df; ncol += df; }
    for (int v = 0; v < K; v++) col[v] = nc[v];
    if (ncol == nold || ncol == K) return;
    nold = ncol;
  }
}
static inline int twins(int v, int w) {
  if (CM[v][w] != 0) return 0;
  for (int u = 0; u < K; u++) if (u != v && u != w && CM[v][u] != CM[w][u]) return 0;
  return 1;
}
static void csearch(int *col) {
  refine(col);
  int cnt[10] = {0};
  for (int v = 0; v < K; v++) cnt[col[v]]++;
  int target = -1;
  for (int c = 0; c < K; c++) if (cnt[c] > 1) { target = c; break; }
  if (target < 0) {
    int perm[10]; uint8_t key[48];
    for (int v = 0; v < K; v++) perm[col[v]] = v;
    for (int p = 0; p < NP; p++) key[p] = (uint8_t)(int8_t)CM[perm[PI[p]]][perm[PJ[p]]];
    if (!HAVEB || memcmp(key, BKEY, NP) < 0) { memcpy(BKEY, key, NP); memcpy(BPERM, perm, sizeof(perm)); HAVEB = 1; }
    return;
  }
  int mem[10], nm = 0;
  for (int v = 0; v < K; v++) if (col[v] == target) mem[nm++] = v;
  for (int a = 0; a < nm; a++) {
    int v = mem[a], skip = 0;
    for (int b = 0; b < a && !skip; b++) if (twins(mem[b], v)) skip = 1;
    if (skip) continue;
    int nc[10];
    for (int u = 0; u < K; u++) nc[u] = col[u] > target ? col[u] + 1 : (col[u] == target ? (u == v ? target : target + 1) : col[u]);
    csearch(nc);
  }
}
static void canon(const int8_t *d, uint8_t *key, int *perm) {
  tomat(d, CM); HAVEB = 0;
  int col[10] = {0};
  csearch(col);
  memcpy(key, BKEY, NP);
  if (perm) memcpy(perm, BPERM, sizeof(int) * K);
}

/* ---------------- leaf values ---------------- */
static TLS int RS[10][1024];
static void rowsums(int M[10][10], int pos) {   // pos: use max(M,0) (W) or M (R)
  int F = 1 << K;
  for (int x = 0; x < K; x++) {
    RS[x][0] = 0;
    for (int T = 1; T < F; T++) { int j = __builtin_ctz(T); int m = M[x][j]; if (pos && m < 0) m = 0; RS[x][T] = RS[x][T & (T - 1)] + m; }
  }
}
static int l1(const int8_t *d) { int s = 0; for (int p = 0; p < NP; p++) s += d[p] < 0 ? -d[p] : d[p]; return s; }
// R: max over orders of S_s(d)
static TLS int HM[1024];
static int maxS(const int8_t *d) {
  int M[10][10]; tomat(d, M); rowsums(M, 0);
  int F = 1 << K; HM[0] = 0;
  for (int T = 1; T < F; T++) {
    int best = -100000;
    for (int t = T; t; t &= t - 1) { int x = __builtin_ctz(t); int Tp = T ^ (1 << x); int v = HM[Tp] + RS[x][Tp]; if (v > best) best = v; }
    HM[T] = best;
  }
  return HM[F - 1];
}
// W: Mx[x] = sum_{s top x} 2^{(t+S_s)/2}, t = games played (t == l1 mod 2)
static TLS u64 GW[1024];
static void topmass(const int8_t *d, int t, u64 *Mx) {
  int M[10][10]; tomat(d, M); rowsums(M, 1);
  int F = 1 << K; GW[0] = 1;
  for (int T = 1; T < F; T++) {
    u64 s = 0;
    for (int u = T; u; u &= u - 1) { int x = __builtin_ctz(u); int Tp = T ^ (1 << x); s += GW[Tp] << RS[x][Tp]; }
    GW[T] = s;
  }
  int sh = (t - l1(d)) / 2;
  for (int x = 0; x < K; x++) { int Tp = (F - 1) ^ (1 << x); Mx[x] = (GW[Tp] << RS[x][Tp]) << sh; }
}
static u64 leaf(const int8_t *d) {
  if (KIND == 0) { int m = maxS(d); return (u64)1 << ((N + m) / 2); }
  u64 Mx[10]; topmass(d, N, Mx); u64 b = 0;
  for (int x = 0; x < K; x++) if (Mx[x] > b) b = Mx[x];
  return b;
}

/* ---------------- volume bounds ---------------- */
static u64 BINOM[40][40];
static void init_binom(void) { for (int n = 0; n < 40; n++) { BINOM[n][0] = 1; for (int k = 1; k <= n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + (k <= n - 1 ? BINOM[n - 1][k] : 0); } }
typedef struct { u128 val; u128 mult; } VM;
static int vmcmp(const void *a, const void *b) { u128 x = ((const VM *)a)->val, y = ((const VM *)b)->val; return x < y ? 1 : (x > y ? -1 : 0); }
static u128 topsum(VM *a, int n, u128 slots) {
  qsort(a, n, sizeof(VM), vmcmp);
  u128 s = 0;
  for (int i = 0; i < n && slots; i++) { u128 m = a[i].mult < slots ? a[i].mult : slots; s += m * a[i].val; slots -= m; }
  return s;
}
// count of orders by upset level (deficit/2) relative to the max, truncated at L
static TLS u64 CNT[1024][40];
static void levelcounts(const int8_t *d, int L, u64 *c) {
  int M[10][10]; tomat(d, M); rowsums(M, 0);
  int F = 1 << K; HM[0] = 0;
  for (int T = 1; T < F; T++) {
    int best = -100000;
    for (int t = T; t; t &= t - 1) { int x = __builtin_ctz(t); int Tp = T ^ (1 << x); int v = HM[Tp] + RS[x][Tp]; if (v > best) best = v; }
    HM[T] = best;
  }
  memset(CNT[0], 0, sizeof(CNT[0])); CNT[0][0] = 1;
  for (int T = 1; T < F; T++) {
    memset(CNT[T], 0, sizeof(u64) * (L + 1));
    for (int t = T; t; t &= t - 1) {
      int x = __builtin_ctz(t); int Tp = T ^ (1 << x);
      int del = HM[T] - RS[x][Tp] - HM[Tp];   // even, >= 0
      int sh = del / 2;
      for (int k = 0; k + sh <= L; k++) CNT[T][k + sh] += CNT[Tp][k];
    }
  }
  memcpy(c, CNT[F - 1], sizeof(u64) * (L + 1));
}
// upper bound on sum over leaves below state (d at depth t, r games left)
static u128 vbound(const int8_t *d, int r) {
  int t = N - r;
  VM a[400]; int n = 0;
  if (KIND == 0) {
    u64 c[40]; int L = r < 2 ? r : 2;
    levelcounts(d, L, c);
    // are the slots filled using only e = k+u <= L ?
    u128 cum = 0;
    for (int e = 0; e <= L; e++) for (int k = 0; k <= e; k++) cum += (u128)c[k] * BINOM[r][e - k];
    if (cum < ((u128)1 << r) && L < r) { L = r; levelcounts(d, L, c); }
    int m = HM[(1 << K) - 1]; int top = (t + m) / 2;   // weight of a level-k order now: 2^{top-k}
    for (int k = 0; k <= L; k++) if (c[k])
      for (int u = 0; u <= r; u++) { a[n].val = (u128)1 << (top - k + r - u); a[n].mult = (u128)c[k] * BINOM[r][u]; n++; }
  } else {
    u64 Mx[10]; topmass(d, t, Mx);
    for (int x = 0; x < K; x++) if (Mx[x])
      for (int u = 0; u <= r; u++) { a[n].val = ((u128)Mx[x]) << (r - u); a[n].mult = BINOM[r][u]; n++; }
  }
  return topsum(a, n, (u128)1 << r);
}

#include "../cbs.h"
static int FRONTCB;
/* ---------------- memo table ---------------- */
static int KL;
static uint8_t *HK; static u64 *HV; static uint8_t *HA; static u64 HCAP, HCNT;
static u64 hfun(const uint8_t *k) { u64 h = 1469598103934665603ULL; for (int i = 0; i < KL; i++) { h ^= k[i]; h *= 1099511628211ULL; } h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32; return h; }
static void hinit(u64 cap) { HCAP = cap; HCNT = 0; HK = malloc(HCAP * KL); HV = malloc(HCAP * 8); HA = malloc(HCAP); memset(HK, 0xFF, HCAP * KL); }
static long hfind(const uint8_t *k) {
  u64 i = hfun(k) & (HCAP - 1);
  for (;;) { uint8_t *s = HK + i * KL; if (s[0] == 0xFF) return -(long)i - 1; if (!memcmp(s, k, KL)) return (long)i; i = (i + 1) & (HCAP - 1); }
}
static void hput(const uint8_t *k, u64 v, int a);
static void hgrow(void) {
  uint8_t *ok = HK; u64 *ov = HV; uint8_t *oa = HA; u64 oc = HCAP;
  hinit(oc * 2);
  for (u64 i = 0; i < oc; i++) if (ok[i * KL] != 0xFF) hput(ok + i * KL, ov[i], oa[i]);
  free(ok); free(ov); free(oa);
}
static void hput(const uint8_t *k, u64 v, int a) {
  if ((HCNT + 1) * 10 > HCAP * 7) hgrow();
  long f = hfind(k); u64 i;
  if (f >= 0) i = f; else { i = (u64)(-f - 1); HCNT++; }
  memcpy(HK + i * KL, k, KL); HV[i] = v; HA[i] = (uint8_t)a;
}

/* ---------------- restricted actions ---------------- */
static TLS int REP[10], SECOND[10];
static void twinclasses(const int8_t *cd) {
  int M[10][10]; tomat(cd, M);
  for (int v = 0; v < K; v++) { REP[v] = v; SECOND[v] = -1; }
  for (int v = 0; v < K; v++) for (int w = 0; w < v; w++) if (REP[w] == w) {
    int tw = M[v][w] == 0;
    for (int u = 0; u < K && tw; u++) if (u != v && u != w && M[v][u] != M[w][u]) tw = 0;
    if (tw) { REP[v] = w; if (SECOND[w] < 0) SECOND[w] = v; break; }
  }
}
static inline int pairrep(int p) {
  int i = PI[p], j = PJ[p];
  if (REP[i] != REP[j]) return REP[i] == i && REP[j] == j;
  return REP[i] == i && SECOND[i] == j;
}
static int allowed(const int8_t *cd, int r, int *acts) {
  int t = N - r, n = 0;
  twinclasses(cd);
  if (MODE == 2 || t < RESTRICT_FROM || RM >= K || MODE == 0 || MODE == 3) { for (int p = 0; p < NP; p++) if (pairrep(p)) acts[n++] = p; return n; }
  // rank players by top-mass (W) or by score-based mass (R uses same top-mass heuristic)
  u64 Mx[10]; topmass(cd, t, Mx);
  int ord[10]; for (int x = 0; x < K; x++) ord[x] = x;
  for (int a = 1; a < K; a++) { int x = ord[a], b = a - 1; while (b >= 0 && Mx[ord[b]] < Mx[x]) { ord[b + 1] = ord[b]; b--; } ord[b + 1] = x; }
  int in[10] = {0};
  for (int a = 0; a < RM && a < K; a++) in[ord[a]] = 1;
  // extend through ties at the cut so the action set is labelling-independent
  if (RM < K) { u64 cut = Mx[ord[RM - 1]]; for (int x = 0; x < K; x++) if (Mx[x] == cut) in[x] = 1; }
  for (int p = 0; p < NP; p++) if (in[PI[p]] && in[PJ[p]] && pairrep(p)) acts[n++] = p;
  return n;
}

/* ---------------- DP ---------------- */
static u64 NODES;
static u64 V(const int8_t *d, int r) {
  if (r == 0) return leaf(d);
  uint8_t key[48];
  canon(d, key + 1, NULL);
  key[0] = (uint8_t)r;
  long f = hfind(key);
  if (f >= 0) return HV[f];
  NODES++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  u64 best = 0; int barg = 255;
  if (MODE == 2 && N - r == DEPTH) {
    u128 b = vbound(cd, r);
    if (FRONTCB && KIND == 1) { u128 c = cbs(cd, N - r, r); if (FRONTCB == 2 || c < b) b = c; }
    if (b >> 63) { fprintf(stderr, "overflow\n"); exit(1); }
    best = (u64)b;
  } else {
    int acts[45]; int na = allowed(cd, r, acts);
    for (int ai = 0; ai < na; ai++) {
      int p = acts[ai];
      cd[p]++; u64 a = V(cd, r - 1); cd[p] -= 2; u64 b = V(cd, r - 1); cd[p]++;
      if (a + b > best) { best = a + b; barg = p; }
    }
  }
  hput(key, best, barg);
  return best;
}


/* branch and bound: exact depth-DEPTH value with frontier volume bound; actions ordered by child bounds, pruned when
   B(c+)+B(c-) <= best (valid because the volume bound is excessive: B >= any deeper value). DEPTH=N gives the exact optimum. */
typedef struct { u128 b; int p; u128 bp, bm; } ACT;
static int actcmp(const void *a, const void *b) { u128 x = ((const ACT *)a)->b, y = ((const ACT *)b)->b; return x < y ? 1 : (x > y ? -1 : 0); }
static u64 PRUNED; static int BEAM; static int FASCUT = -1; static int BEAMDIRTY;
static u128 bnd(const int8_t *d, int r) { if (r == 0) return leaf(d); return vbound(d, r); }
static u64 Vbb(const int8_t *d, int r) {
  if (r == 0) return leaf(d);
  uint8_t key[48];
  canon(d, key + 1, NULL);
  key[0] = (uint8_t)r;
  long f = hfind(key);
  if (f >= 0) return HV[f];
  NODES++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  u64 best = 0; int barg = 255;
  int fascut = 0;
  if (FASCUT >= 0) { int t = N - r; int fas = (t - maxS(cd)) / 2; if (fas > FASCUT) fascut = 1; }
  int lbeam = BEAM;
  if (fascut && BEAMDIRTY) { fascut = 0; lbeam = BEAMDIRTY; }   // lower-bound mode: beam search below the cut
  if (N - r >= DEPTH || fascut) {
    u128 b = vbound(cd, r);
    best = (u64)b;
  } else {
    ACT A[45]; int na = 0;
    int acts[45]; int nal = allowed(cd, r, acts);
    for (int ai = 0; ai < nal; ai++) {
      int p = acts[ai];
      cd[p]++; u128 b1 = bnd(cd, r - 1); cd[p] -= 2; u128 b2 = bnd(cd, r - 1); cd[p]++;
      A[na].b = b1 + b2; A[na].p = p; A[na].bp = b1; A[na].bm = b2; na++;
    }
    qsort(A, na, sizeof(ACT), actcmp);
    for (int ai = 0; ai < na; ai++) {
      if (lbeam && ai >= lbeam) break;
      if (A[ai].b <= best) { PRUNED += na - ai; break; }
      int p = A[ai].p;
      cd[p]++; u64 a = Vbb(cd, r - 1); cd[p] -= 2;
      if ((u128)a + A[ai].bm <= best) { cd[p]++; continue; }
      u64 b = Vbb(cd, r - 1); cd[p]++;
      if (a + b > best) { best = a + b; barg = p; }
    }
    if (barg == 255) barg = A[0].p;
  }
  hput(key, best, barg);
  return best;
}


/* Q4 search heuristics. VBT_H=1: order additive games by the smaller child's Berlekamp weight
   w(c) = r*|A0(c)| + |A1(c)| (A0/A1 = orders with 0/1 upsets so far; the child has r-1 games left), largest first,
   and test the child with the smaller weight first. VBT_SEED: random perturbation of the order. */
static int VH = 0; static u64 VSEED2 = 0, VRNG2 = 0x9E3779B97F4A7C15ull; static int VNOISE2 = 0;
static u64 vrand(void) { VRNG2 ^= VRNG2 << 13; VRNG2 ^= VRNG2 >> 7; VRNG2 ^= VRNG2 << 17; return VRNG2; }
static u64 wchild(const int8_t *cd, int rr) { u64 c[40]; levelcounts(cd, 1, c); return c[0] * (u64)(rr + 1) + c[1]; }
typedef struct { int p; u64 wp, wm; u128 key; } HACT;
static int hactcmp(const void *a, const void *b) { u128 x = ((const HACT *)a)->key, y = ((const HACT *)b)->key; return x < y ? 1 : (x > y ? -1 : 0); }
/* fills acts in search order; first[i] = 1 if the +child should be tested first */
static int order_additive(int8_t *cd, int r, int *outp, int *firstplus) {
  u128 b0 = vbound(cd, r);
  int acts[45]; int na = allowed(cd, r, acts);
  HACT A[45]; int n = 0;
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); u64 w1 = VH ? wchild(cd, r - 1) : 0; cd[p] -= 2; u128 b2 = bnd(cd, r - 1); u64 w2 = VH ? wchild(cd, r - 1) : 0; cd[p]++;
    if (b1 + b2 != b0) continue;
    A[n].p = p; A[n].wp = w1; A[n].wm = w2;
    if (VH) A[n].key = (u128)(w1 < w2 ? w1 : w2);
    else A[n].key = b1 < b2 ? b1 : b2;
    n++;
  }
  qsort(A, n, sizeof(HACT), hactcmp);
  if (VSEED2 && n > 1) for (int a = 0; a + 1 < n; a++) if ((int)(vrand() % 1000) < VNOISE2) { int b = a + 1 + (int)((vrand() >> 20) % (u64)(n - a - 1)); HACT t = A[a]; A[a] = A[b]; A[b] = t; }
  for (int i = 0; i < n; i++) { outp[i] = A[i].p; firstplus[i] = VH ? (A[i].wp <= A[i].wm) : 1; }
  return n;
}
/* VB-tightness search: a strategy attains the volume bound iff at every node of it VB(node) = VB(c+) + VB(c-)
   for the chosen game and both children are tight (VB is excessive). Boolean DFS over additive games, memo 0/1. */
static u64 VBTN, VLIMIT = 0; static FILE *VDUMP = 0; static u64 VSEED = 0, VRNG = 88172645463325252ull; static int VNOISE = 300;
static int vbt(const int8_t *d, int r) {
  if (r == 0) return 1;
  uint8_t key[48];
  canon(d, key + 1, NULL);
  key[0] = (uint8_t)r;
  long f = hfind(key);
  if (f >= 0) return (int)HV[f];
  VBTN++;
  if (VLIMIT && VBTN > VLIMIT) exit(4);   /* restart portfolio: give up this seed */
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  if (VDUMP) { fprintf(VDUMP, "%d", r); for (int p = 0; p < NP; p++) fprintf(VDUMP, " %d", cd[p]); fputc('\n', VDUMP); }
  int ps[45], fp[45]; int n = order_additive(cd, r, ps, fp);
  int ok = 0, arg = 255;
  for (int ai = 0; ai < n && !ok; ai++) {
    int p = ps[ai]; int s1 = fp[ai] ? 1 : -1;   /* first child: cd[p] += s1 */
    cd[p] += s1; int t1 = vbt(cd, r - 1); cd[p] -= 2 * s1;
    int t2 = t1 ? vbt(cd, r - 1) : 0; cd[p] += s1;
    if (t1 && t2) { ok = 1; arg = p; }
  }
  hput(key, (u64)ok, arg);
  return ok;
}

/* limited-discrepancy tightness search: at each node the i-th additive game (heuristic order) costs i discrepancies;
   every path may spend at most D. Memo value: 1 = tight, 2 + 255 = refuted (complete), else 2 + largest budget known
   to fail. Returns 1 tight, 0 refuted (complete), 2 failed within the budget. */
static u64 VLN;
static int vbl(const int8_t *d, int r, int D) {
  if (r == 0) return 1;
  uint8_t key[48];
  canon(d, key + 1, NULL);
  key[0] = (uint8_t)(r | 0x40);
  long f = hfind(key);
  if (f >= 0) { u64 v = HV[f]; if (v == 1) return 1; if (v == 2 + 255) return 0; if ((int)(v - 2) >= D) return 2; }
  VLN++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  int ps[45], fp[45]; int n = order_additive(cd, r, ps, fp);
  int ok = 0, arg = 255, complete = (n <= D + 1);
  for (int ai = 0; ai < n && ai <= D && !ok; ai++) {
    int p = ps[ai]; int s1 = fp[ai] ? 1 : -1;
    cd[p] += s1; int t1 = vbl(cd, r - 1, D - ai); cd[p] -= 2 * s1;
    int t2 = (t1 == 1) ? vbl(cd, r - 1, D - ai) : 0; cd[p] += s1;
    if (t1 == 1 && t2 == 1) { ok = 1; arg = p; }
    else if (t1 == 2 || (t1 == 1 && t2 == 2)) complete = 0;
  }
  u64 val = ok ? 1 : (u64)(2 + (complete ? 255 : D));
  hput(key, val, arg);
  return ok ? 1 : (complete ? 0 : 2);
}

/* proof extraction after a complete LDS refutation (memo flag 0x40: 1 = tight, 2 + 255 = refuted completely) */
static FILE *XDUMPL; static u64 XNL;
static int vstatus_l(const int8_t *d, int r) {
  if (r == 0) return 1;
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)(r | 0x40);
  long f = hfind(key); if (f < 0) return -1; u64 v = HV[f]; return v == 1 ? 1 : (v == 2 + 255 ? 0 : -1);
}
static int visited_l(const int8_t *d, int r) {
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)(r | 0xC0); return hfind(key) >= 0;
}
static void vextract_l(const int8_t *d, int r) {
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)(r | 0xC0);
  if (hfind(key) >= 0) return;
  hput(key, 1, 255); XNL++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  fprintf(XDUMPL, "%d", r); for (int p = 0; p < NP; p++) fprintf(XDUMPL, " %d", cd[p]); fputc('\n', XDUMPL);
  u128 b0 = vbound(cd, r);
  int acts[45]; int na = allowed(cd, r, acts);
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); cd[p] -= 2; u128 b2 = bnd(cd, r - 1); cd[p]++;
    if (b1 + b2 != b0) continue;
    cd[p]++; int s1 = vstatus_l(cd, r - 1), v1 = (r - 1 > 0) && visited_l(cd, r - 1); cd[p] -= 2;
    int s2 = vstatus_l(cd, r - 1), v2 = (r - 1 > 0) && visited_l(cd, r - 1); cd[p]++;
    int pick = 0;
    if (s1 == 0 && v1) pick = 1; else if (s2 == 0 && v2) pick = 2; else if (s1 == 0) pick = 1; else if (s2 == 0) pick = 2;
    if (pick == 1) { cd[p]++; vextract_l(cd, r - 1); cd[p]--; }
    else if (pick == 2) { cd[p]--; vextract_l(cd, r - 1); cd[p]++; }
    else { fprintf(stderr, "extract_l: additive game with no refuted child (r=%d p=%d s=%d,%d)\n", r, p, s1, s2); exit(3); }
  }
}

/* proof minimisation: VBT_MINPROOF=in.txt VBT_XDUMP=out.txt. Loads a refutation proof set (states marked refuted),
   computes tree costs cost(s) = 1 + sum over additive games of the cheaper refuted child (memo flag 0x20), and
   re-extracts preferring already-extracted children, then cheaper ones. */
static u64 cost_l(int8_t *d, int r) {
  if (r == 0) return (u64)1 << 50;
  uint8_t key[48]; canon(d, key + 1, NULL);
  key[0] = (uint8_t)(r | 0x40); long f = hfind(key); if (f < 0 || HV[f] != 2 + 255) return (u64)1 << 50;
  key[0] = (uint8_t)(r | 0x20); f = hfind(key); if (f >= 0) return HV[f];
  hput(key, (u64)1 << 50, 255);   /* cycle guard (r decreases, so none) */
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  u128 b0 = vbound(cd, r); int acts[45]; int na = allowed(cd, r, acts);
  u64 c = 1;
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); cd[p] -= 2; u128 b2 = bnd(cd, r - 1); cd[p]++;
    if (b1 + b2 != b0) continue;
    cd[p]++; u64 c1 = cost_l(cd, r - 1); cd[p] -= 2; u64 c2 = cost_l(cd, r - 1); cd[p]++;
    u64 m = c1 < c2 ? c1 : c2; c += m; if (c > ((u64)1 << 50)) c = (u64)1 << 50;
  }
  key[0] = (uint8_t)(r | 0x20); hput(key, c, 255);
  return c;
}
static void vextract_min(const int8_t *d, int r) {
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)(r | 0xC0);
  if (hfind(key) >= 0) return;
  hput(key, 1, 255); XNL++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  fprintf(XDUMPL, "%d", r); for (int p = 0; p < NP; p++) fprintf(XDUMPL, " %d", cd[p]); fputc('\n', XDUMPL);
  u128 b0 = vbound(cd, r); int acts[45]; int na = allowed(cd, r, acts);
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); cd[p] -= 2; u128 b2 = bnd(cd, r - 1); cd[p]++;
    if (b1 + b2 != b0) continue;
    cd[p]++; int s1 = vstatus_l(cd, r - 1), v1 = (r - 1 > 0) && visited_l(cd, r - 1); u64 c1 = cost_l(cd, r - 1); cd[p] -= 2;
    int s2 = vstatus_l(cd, r - 1), v2 = (r - 1 > 0) && visited_l(cd, r - 1); u64 c2 = cost_l(cd, r - 1); cd[p]++;
    int pick = 0;
    if (s1 == 0 && v1) pick = 1; else if (s2 == 0 && v2) pick = 2;
    else if (s1 == 0 && s2 == 0) pick = c1 <= c2 ? 1 : 2; else if (s1 == 0) pick = 1; else if (s2 == 0) pick = 2;
    if (pick == 1) { cd[p]++; vextract_min(cd, r - 1); cd[p]--; }
    else if (pick == 2) { cd[p]--; vextract_min(cd, r - 1); cd[p]++; }
    else { fprintf(stderr, "minproof: additive game with no refuted child (r=%d p=%d)\n", r, p); exit(3); }
  }
}

/* proof extraction after a refutation: refuted nodes only; for each additive game one refuted child */
static FILE *XDUMP; static u64 XN;
static int vstatus(const int8_t *d, int r) {
  if (r == 0) return 1;
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)r;
  long f = hfind(key); return f >= 0 ? (int)HV[f] : -1;
}
static void vextract(const int8_t *d, int r) {
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)(r | 0x80);
  if (hfind(key) >= 0) return;
  hput(key, 1, 255); XN++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  fprintf(XDUMP, "%d", r); for (int p = 0; p < NP; p++) fprintf(XDUMP, " %d", cd[p]); fputc('\n', XDUMP);
  u128 b0 = vbound(cd, r);
  int acts[45]; int na = allowed(cd, r, acts);
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); cd[p] -= 2; u128 b2 = bnd(cd, r - 1); cd[p]++;
    if (b1 + b2 != b0) continue;
    cd[p]++; int s1 = vstatus(cd, r - 1); cd[p] -= 2; int s2 = vstatus(cd, r - 1); cd[p]++;
    if (s1 == 0) { cd[p]++; vextract(cd, r - 1); cd[p]--; }
    else if (s2 == 0) { cd[p]--; vextract(cd, r - 1); cd[p]++; }
    else { fprintf(stderr, "extract: additive game with no refuted child (r=%d p=%d s=%d,%d)\n", r, p, s1, s2); exit(3); }
  }
}

/* min-loss search (IDA*-style). For any strategy, VB(root) - value = sum over its internal nodes of
   loss = VB(node) - VB(c+) - VB(c-) >= 0 (telescoping; leaves have VB = leaf value). ml(d,r,B) returns the exact
   minimum total loss if it is <= B, else a lower bound > B. Memo: HV = bound, HA = 1 if exact. */
static u64 MLN; static int MLK;
#define MLINF (~(u64)0 >> 2)
static u64 ml(const int8_t *d, int r, u64 B) {
  if (r == 0) return 0;
  uint8_t key[48];
  canon(d, key + 1, NULL);
  key[0] = (uint8_t)r;
  long f = hfind(key);
  if (f >= 0) { if (HA[f] == 1 || HV[f] > B) return HV[f]; }
  MLN++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  u128 b0 = vbound(cd, r);
  int acts[45]; int na = allowed(cd, r, acts);
  ACT A[45];
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); cd[p] -= 2; u128 b2 = bnd(cd, r - 1); cd[p]++;
    A[ai].p = p; A[ai].b = b0 - b1 - b2; A[ai].bp = b1; A[ai].bm = b2;
  }
  for (int a = 1; a < na; a++) { ACT x = A[a]; int b = a - 1; while (b >= 0 && A[b].b > x.b) { A[b + 1] = A[b]; b--; } A[b + 1] = x; }
  u64 best = MLINF, lb = MLINF, budget = B; int barg = 255;
  if (MLK && na > MLK) na = MLK;   // heuristic: only the MLK lowest-loss games (then the result is a lower bound on value only)
  for (int ai = 0; ai < na; ai++) {
    u64 la = (u64)A[ai].b;
    if (la > budget) { if (la < lb) lb = la; break; }
    int p = A[ai].p; u64 rem = budget - la;
    cd[p]++; u64 l1 = ml(cd, r - 1, rem); cd[p] -= 2;
    if (l1 > rem) { cd[p]++; if (la + l1 < lb) lb = la + l1; continue; }
    u64 l2 = ml(cd, r - 1, rem - l1); cd[p]++;
    if (l2 > rem - l1) { if (la + l1 + l2 < lb) lb = la + l1 + l2; continue; }
    u64 tot = la + l1 + l2;
    if (tot < best) { best = tot; barg = p; if (best == 0) break; budget = best - 1; }
  }
  if (best != MLINF) { hput(key, best, barg); long g = hfind(key); HA[g] = 1; HV[g] = best; return best; }
  if (lb <= B) lb = B + 1;
  long g = hfind(key);
  if (g < 0 || HA[g] != 1) hput(key, lb, 0);
  return lb;
}

/* dump strategy tree: preorder, one line per game "i j" (i,j original labels); then subtree i-wins, then j-wins */
static FILE *DF;
static void dump(int8_t *d, int r) {
  if (r == 0) return;
  uint8_t key[48]; int perm[10];
  canon(d, key + 1, perm); key[0] = (uint8_t)r;
  long f = hfind(key);
  if (f < 0) { fprintf(stderr, "dump: missing state\n"); exit(1); }
  int p = HA[f];
  if (p == 255) { fprintf(stderr, "dump: no action\n"); exit(1); }
  int i = perm[PI[p]], j = perm[PJ[p]];
  fprintf(DF, "%d %d\n", i, j);
  int q = PID[i][j]; int s = i < j ? 1 : -1;
  d[q] += s; dump(d, r - 1); d[q] -= 2 * s; dump(d, r - 1); d[q] += s;
}

/* JSON strategy: {"play":[i,j],"win":<play[0] beats play[1]>,"loss":<play[1] beats play[0]>}, leaves {} = Bayes guess */
static int DKEYFLAG = 0;   /* 0x40: follow the LDS memo */
static void dumpjson(int8_t *d, int r) {
  if (r == 0) { fputs("{}", DF); return; }
  uint8_t key[48]; int perm[10];
  canon(d, key + 1, perm); key[0] = (uint8_t)(r | DKEYFLAG);
  long f = hfind(key);
  if (f < 0 || HA[f] == 255) { fprintf(stderr, "dumpjson: missing state/action\n"); exit(1); }
  int p = HA[f];
  int i = perm[PI[p]], j = perm[PJ[p]];
  fprintf(DF, "{\"play\":[%d,%d],\"win\":", i, j);
  int q = PID[i][j]; int s = i < j ? 1 : -1;
  d[q] += s; dumpjson(d, r - 1); fputs(",\"loss\":", DF); d[q] -= 2 * s; dumpjson(d, r - 1); d[q] += s;
  fputc('}', DF);
}

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: mm R|W K N exact|restr|bound [param] [restrict_from] [dumpfile]\n"); return 1; }
  KIND = argv[1][0] == 'W'; K = atoi(argv[2]); N = atoi(argv[3]);
  if (!strcmp(argv[4], "exact")) MODE = 0; else if (!strcmp(argv[4], "restr")) MODE = 1; else if (!strcmp(argv[4], "bb")) MODE = 3; else if (!strcmp(argv[4], "vbt")) MODE = 4; else if (!strcmp(argv[4], "ml")) MODE = 5; else MODE = 2;
  DEPTH = N;
  if (argc > 5) { if (MODE == 1) RM = atoi(argv[5]); else DEPTH = atoi(argv[5]); }
  if (MODE == 2 && argc <= 5) DEPTH = 0;
  if (argc > 6) RESTRICT_FROM = atoi(argv[6]);
  init_pairs(); init_binom(); KL = NP + 1;
  if (getenv("BEAM")) BEAM = atoi(getenv("BEAM"));
  if (getenv("MLK")) MLK = atoi(getenv("MLK"));
  if (getenv("FASCUT")) FASCUT = atoi(getenv("FASCUT"));
  if (getenv("BEAMDIRTY")) BEAMDIRTY = atoi(getenv("BEAMDIRTY"));
  if (getenv("FRONTCB")) FRONTCB = atoi(getenv("FRONTCB"));
  hinit(1 << 20);
  int8_t d[45] = {0};
  u64 v;
  /* parallel helpers: ENUM=k prints canonical states at depth k; SUB="t d0 d1 ..." solves from that state (Vbb);
     PRELOAD=file loads lines "r d0 .. d_{NP-1} value" into the memo before solving from the root */
  if (getenv("ENUM")) {
    int k = atoi(getenv("ENUM"));
    uint8_t *cur = calloc(1 << 20, NP + 1), *nx = calloc(1 << 20, NP + 1); int nc = 1, nn;
    memset(cur, 0, NP);
    for (int t = 0; t < k; t++) {
      nn = 0;
      for (int a = 0; a < nc; a++) {
        int8_t c[45]; memcpy(c, cur + a * (NP + 1), NP);
        for (int p = 0; p < NP; p++) for (int sg = -1; sg <= 1; sg += 2) {
          c[p] += sg; uint8_t key[48]; canon(c, key, NULL); c[p] -= sg;
          int dup = 0; for (int b = 0; b < nn && !dup; b++) if (!memcmp(nx + b * (NP + 1), key, NP)) dup = 1;
          if (!dup) memcpy(nx + (nn++) * (NP + 1), key, NP);
        }
      }
      uint8_t *tmp = cur; cur = nx; nx = tmp; nc = nn;
    }
    for (int a = 0; a < nc; a++) { printf("%d", k); for (int p = 0; p < NP; p++) printf(" %d", (int8_t)cur[a * (NP + 1) + p]); printf("\n"); }
    return 0;
  }
  if (getenv("SUB")) {
    char *q = getenv("SUB"); int t = (int)strtol(q, &q, 10);
    for (int p = 0; p < NP; p++) d[p] = (int8_t)strtol(q, &q, 10);
    u64 x = Vbb(d, N - t);
    printf("%d", t); for (int p = 0; p < NP; p++) printf(" %d", d[p]); printf(" %llu\n", (unsigned long long)x);
    return 0;
  }
  if (getenv("PRELOAD")) {
    FILE *pf = fopen(getenv("PRELOAD"), "r"); int t; int nl = 0;
    while (fscanf(pf, "%d", &t) == 1) {
      int8_t c[45]; for (int p = 0; p < NP; p++) { int x; if (fscanf(pf, "%d", &x) != 1) return 1; c[p] = x; }
      unsigned long long val; if (fscanf(pf, "%llu", &val) != 1) return 1;
      uint8_t key[48]; canon(c, key + 1, NULL); key[0] = (uint8_t)(N - t); hput(key, (u64)val, 255); nl++;
    }
    fclose(pf); fprintf(stderr, "preloaded %d states\n", nl);
  }
  if (MODE == 4) {
    if (getenv("VBT_SEED")) { VSEED = strtoull(getenv("VBT_SEED"), 0, 10); VRNG ^= VSEED * 0x9E3779B97F4A7C15ull; if (!VRNG) VRNG = 1; }
    if (getenv("VBT_NOISE")) VNOISE = atoi(getenv("VBT_NOISE"));
    if (getenv("VBT_MINPROOF")) {
      FILE *fi = fopen(getenv("VBT_MINPROOF"), "r"); int r, nl = 0;
      while (fscanf(fi, "%d", &r) == 1) {
        int8_t c[45]; for (int p = 0; p < NP; p++) { int x; if (fscanf(fi, "%d", &x) != 1) return 1; c[p] = x; }
        uint8_t key[48]; canon(c, key + 1, NULL); key[0] = (uint8_t)(r | 0x40); hput(key, 2 + 255, 255); nl++;
      }
      fclose(fi);
      fprintf(stderr, "minproof: loaded %d states, root cost %llu\n", nl, (unsigned long long)cost_l(d, N));
      XDUMPL = fopen(getenv("VBT_XDUMP"), "w"); vextract_min(d, N); fclose(XDUMPL);
      printf("R K=%d N=%d minproof %d -> %llu states\n", K, N, nl, (unsigned long long)XNL);
      return 0;
    }
    if (getenv("VBT_DUMP")) VDUMP = fopen(getenv("VBT_DUMP"), "w");
    if (getenv("VBT_H")) VH = atoi(getenv("VBT_H"));
    if (getenv("VBT_LIMIT")) VLIMIT = strtoull(getenv("VBT_LIMIT"), 0, 10);
    if (getenv("VBT_SEED")) { VSEED2 = strtoull(getenv("VBT_SEED"), 0, 10); VRNG2 ^= VSEED2 * 0x2545F4914F6CDD1Dull; if (!VRNG2) VRNG2 = 1; VNOISE2 = getenv("VBT_NOISE") ? atoi(getenv("VBT_NOISE")) : 300; }
    if (getenv("VBT_LDS")) {
      int maxD = atoi(getenv("VBT_LDS")), lok = 0;
      for (int D = 0; D <= maxD && !lok; D++) {
        int rr = vbl(d, N, D); lok = (rr == 1);
        fprintf(stderr, "LDS D=%d ok=%d nodes=%llu memo=%llu\n", D, lok, (unsigned long long)VLN, (unsigned long long)HCNT);
        if (rr == 0) {
          fprintf(stderr, "LDS: root searched completely, not tight\n");
          if (getenv("VBT_XDUMP")) { XDUMPL = fopen(getenv("VBT_XDUMP"), "w"); vextract_l(d, N); fclose(XDUMPL); fprintf(stderr, "extracted %llu refuted states\n", (unsigned long long)XNL); }
          break;
        }
      }
      printf("%s K=%d N=%d LDS VB-tight=%d nodes=%llu\n", KIND ? "W" : "R", K, N, lok, (unsigned long long)VLN);
      if (lok && argc > 7) { DKEYFLAG = 0x40; DF = fopen(argv[7], "w"); fprintf(DF, "{\"K\":%d,\"N\":%d,\"objective\":\"%s\",\"tree\":", K, N, KIND ? "W" : "R"); dumpjson(d, N); fputs("}\n", DF); fclose(DF); }
      return 0;
    }
    int ok = vbt(d, N);
    if (VDUMP) fclose(VDUMP);
    if (!ok && getenv("VBT_XDUMP")) { XDUMP = fopen(getenv("VBT_XDUMP"), "w"); vextract(d, N); fclose(XDUMP); fprintf(stderr, "extracted %llu refuted states\n", (unsigned long long)XN); }
    printf("%s K=%d N=%d VB-tight=%d nodes=%llu vb=%llu\n", KIND ? "W" : "R", K, N, ok, (unsigned long long)VBTN, (unsigned long long)vbound(d, N));
    if (ok && argc > 7) { DF = fopen(argv[7], "w"); fprintf(DF, "{\"K\":%d,\"N\":%d,\"objective\":\"%s\",\"tree\":", K, N, KIND ? "W" : "R"); dumpjson(d, N); fputs("}\n", DF); fclose(DF); }
    return 0;
  }
  if (MODE == 5) {
    u64 vb = (u64)vbound(d, N), B = 0, L;
    for (;;) {
      L = ml(d, N, B);
      fprintf(stderr, "budget %llu -> %llu (nodes %llu, memo %llu)\n", (unsigned long long)B, (unsigned long long)L, (unsigned long long)MLN, (unsigned long long)HCNT);
      if (L <= B) break;
      B = L;
    }
    v = vb - L;
  } else
  v = MODE == 3 ? Vbb(d, N) : V(d, N);
  u128 den = 1; for (int i = 2; i <= K; i++) den *= i; for (int i = 0; i < N; i++) den *= 3;
  printf("%s K=%d N=%d mode=%s param=%d from=%d num=%llu den=%llu states=%llu\n", KIND ? "W" : "R", K, N, argv[4], MODE == 1 ? RM : DEPTH, RESTRICT_FROM,
         (unsigned long long)v, (unsigned long long)den, (unsigned long long)NODES);
  if (MODE == 3) printf("  pruned=%llu\n", (unsigned long long)PRUNED);
  if (argc > 7 && MODE != 2 && DEPTH == N) {
    DF = fopen(argv[7], "w");
    if (strstr(argv[7], ".json")) { fprintf(DF, "{\"K\":%d,\"N\":%d,\"objective\":\"%s\",\"tree\":", K, N, KIND ? "W" : "R"); dumpjson(d, N); fputs("}\n", DF); }
    else dump(d, N);
    fclose(DF);
  }
  return 0;
}
