// evo.c - evolved move-ordering programs for VB-attaining ranking trees (Q4, phase 5).
// Build: gcc -O3 -march=native -o evo evo.c   (includes mmr.c)
// Run:   evo K N R0 BEAMTOP BEAMW w0 w1 ... w11 [seed] [out.dat]
// Policy: at a state with r > R0 games left, among the games that keep the volume bound additive, play the one with
// the largest score sum_k w_k F_k (BEAMW best tried at the top BEAMTOP levels, else 1); at r <= R0 the exact
// tightness search (vbt) decides. Score of the program = leaf mass under failed nodes / 2^N (0 = VB attained).
#include <math.h>
#define main mmr_main
#include "mmr.c"
#undef main

#define NFEAT 12
static double WT[NFEAT];
static int R0 = 8, BEAMTOP = 0, BEAMW = 1;
static u64 GSEED = 0;
static u64 GNODES = 0, FAILN[40], FAILM[40];
static double FAILMASS_BY_R[40];

static u64 hmix(u64 x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x; }

/* A0, A1 sizes of a state with rr games left (absolute upsets 0 and 1) */
static void a01(const int8_t *d, int rr, u64 *A0, u64 *A1) {
  u64 c[40]; levelcounts(d, 1, c); int m = HM[(1 << K) - 1]; int t = N - rr; int umin = (t - m) / 2;
  if (umin == 0) { *A0 = c[0]; *A1 = c[1]; } else if (umin == 1) { *A0 = 0; *A1 = c[0]; } else { *A0 = 0; *A1 = 0; }
}
static double slackof(u64 A0, u64 A1, int rr) { return ((double)A0 * (rr + 1) + (double)A1) / (double)((u64)1 << rr) - 1.0; }

/* leader order of a state: players sorted by row score (works for consistent leaders) */
static void leader_rank(const int8_t *d, int *rank) {
  int M[10][10]; tomat(d, M); int sc[10];
  for (int i = 0; i < K; i++) { sc[i] = 0; for (int j = 0; j < K; j++) if (j != i) sc[i] += M[i][j]; }
  for (int i = 0; i < K; i++) { rank[i] = 0; for (int j = 0; j < K; j++) if (sc[j] > sc[i] || (sc[j] == sc[i] && j < i)) rank[i]++; }
}

/* best (over additive games) min-child slack at state d with rr left, and number of additive games */
static void look1(int8_t *d, int rr, double *bestmin, int *nadd) {
  *bestmin = -1e9; *nadd = 0;
  if (rr == 0) { *bestmin = 0; *nadd = 1; return; }
  u128 b0 = vbound(d, rr);
  for (int p = 0; p < NP; p++) {
    d[p]++; u128 b1 = bnd(d, rr - 1); u64 x0, x1; a01(d, rr - 1, &x0, &x1); double s1 = slackof(x0, x1, rr - 1);
    d[p] -= 2; u128 b2 = bnd(d, rr - 1); a01(d, rr - 1, &x0, &x1); double s2 = slackof(x0, x1, rr - 1); d[p]++;
    if (b1 + b2 != b0) continue;
    (*nadd)++; double m = s1 < s2 ? s1 : s2; if (m > *bestmin) *bestmin = m;
  }
}


/* bounded exact tightness search: 1 tight, 0 not tight (both memoised in the vbt memo), -1 budget exhausted */
static u64 BUDGET_LEFT;
static int vbtB(const int8_t *d, int r) {
  if (r == 0) return 1;
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)r;
  long f = hfind(key); if (f >= 0) return (int)HV[f];
  if (BUDGET_LEFT == 0) return -1;
  BUDGET_LEFT--;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  int ps[45], fp[45]; int n = order_additive(cd, r, ps, fp);
  int ok = 0, arg = 255, unknown = 0;
  for (int ai = 0; ai < n && !ok; ai++) {
    int p = ps[ai]; int s1 = fp[ai] ? 1 : -1;
    cd[p] += s1; int t1 = vbtB(cd, r - 1); cd[p] -= 2 * s1;
    int t2 = (t1 == 1) ? vbtB(cd, r - 1) : 0; cd[p] += s1;
    if (t1 == 1 && t2 == 1) { ok = 1; arg = p; }
    else if (t1 == -1 || t2 == -1) unknown = 1;
  }
  if (!ok && unknown) return -1;
  hput(key, (u64)ok, arg);
  return ok;
}
static int REPD = 0; static u64 REPB = 200000; static u64 REPOK = 0, REPTRY = 0;

/* shared exact memo ("learned table"): tightness of (canonical state, r) does not depend on N, so exact results from
   any earlier evaluation (any N, same K) are reused. Record = KL key bytes + value byte + action byte. */
static void memo_load(const char *fn) {
  FILE *f = fopen(fn, "rb"); if (!f) return;
  uint8_t rec[64]; u64 n = 0;
  while (fread(rec, 1, KL + 2, f) == (size_t)(KL + 2)) { hput(rec, rec[KL], rec[KL + 1]); n++; }
  fclose(f); fprintf(stderr, "memo: loaded %llu\n", (unsigned long long)n);
}
static void memo_dump(const char *fn) {
  FILE *f = fopen(fn, "wb"); if (!f) return;
  u64 n = 0;
  for (u64 i = 0; i < HCAP; i++) {
    uint8_t *k = HK + i * KL; if (k[0] == 0xFF) continue;
    if (k[0] >= 1 && k[0] < 40 && HV[i] <= 1) { fwrite(k, 1, KL, f); uint8_t v = (uint8_t)HV[i], a = HA[i]; fputc(v, f); fputc(a, f); n++; }
  }
  fclose(f); fprintf(stderr, "memo: dumped %llu\n", (unsigned long long)n);
}
typedef struct { int p; double sc; } MV;
static int mvcmp(const void *a, const void *b) { double x = ((const MV *)a)->sc, y = ((const MV *)b)->sc; return x < y ? 1 : (x > y ? -1 : 0); }

static u64 greedy(const int8_t *d, int r) {
  if (r <= R0) return vbt(d, r) ? 0 : ((u64)1 << r);
  uint8_t key[48]; canon(d, key + 1, NULL); key[0] = (uint8_t)(r | 0xA0);
  long f = hfind(key); if (f >= 0) return HV[f];
  GNODES++;
  int8_t cd[45]; memcpy(cd, key + 1, NP);
  u128 b0 = vbound(cd, r);
  int acts[45]; int na = allowed(cd, r, acts);
  MV mv[45]; int n = 0;
  int rank[10]; leader_rank(cd, rank);
  u64 A0, A1; a01(cd, r, &A0, &A1);
  int needlook = (WT[4] != 0 || WT[9] != 0);
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u128 b1 = bnd(cd, r - 1); u64 p0, p1; a01(cd, r - 1, &p0, &p1);
    double l1 = 0; int n1 = 0; if (needlook && r - 1 > 0) look1(cd, r - 1, &l1, &n1);
    cd[p] -= 2; u128 b2 = bnd(cd, r - 1); u64 m0, m1; a01(cd, r - 1, &m0, &m1);
    double l2 = 0; int n2 = 0; if (needlook && r - 1 > 0) look1(cd, r - 1, &l2, &n2);
    cd[p]++;
    if (b1 + b2 != b0) continue;
    double s1 = slackof(p0, p1, r - 1), s2 = slackof(m0, m1, r - 1);
    double F[NFEAT];
    F[0] = s1 < s2 ? s1 : s2;
    F[1] = s1 > s2 ? s1 : s2;
    F[2] = A0 ? fabs((double)p0 - (double)m0) / (double)A0 : 0;
    F[3] = (double)(p0 < m0 ? p0 : m0) / (double)((u64)1 << (r - 1));
    F[4] = needlook ? (l1 < l2 ? l1 : l2) : 0;
    int i = PI[p], j = PJ[p]; int dr = rank[i] - rank[j]; if (dr < 0) dr = -dr;
    F[5] = dr == 1;
    F[6] = cd[p] < 0 ? -cd[p] : cd[p];
    F[7] = (double)dr / K;
    F[8] = GSEED ? (double)(hmix(GSEED ^ (u64)key[1] * 1315423911u ^ hfun(key) ^ (u64)p * 2654435761u) % 1000000) / 1e6 : 0;
    F[9] = needlook ? (double)(n1 < n2 ? n1 : n2) / NP : 0;
    F[10] = (double)((rank[i] < rank[j] ? rank[i] : rank[j])) / K;   /* how high in the leader order */
    F[11] = (cd[p] == 0) ? 1.0 : 0.0;                                      /* pair still level */
    double sc = 0; for (int k = 0; k < NFEAT; k++) sc += WT[k] * F[k];
    mv[n].p = p; mv[n].sc = sc; n++;
  }
  u64 best = (u64)1 << r; int barg = 255;
  if (n > 0) {
    qsort(mv, n, sizeof(MV), mvcmp);
    int B = (N - r < BEAMTOP) ? BEAMW : 1; if (B > n) B = n;
    for (int bi = 0; bi < B && best; bi++) {
      int p = mv[bi].p;
      cd[p]++; u64 x = greedy(cd, r - 1); cd[p] -= 2;
      u64 y = (x < best) ? greedy(cd, r - 1) : best; cd[p]++;
      if (x + y < best || barg == 255) { if (x + y < best) best = x + y; barg = p; }
    }
  } else { FAILN[r]++; }
  if (best && REPD && r <= R0 + REPD) {   /* repair: exact search with a node budget */
    REPTRY++; BUDGET_LEFT = REPB; VH = 1;
    if (vbtB(cd, r) == 1) { best = 0; REPOK++; uint8_t k0[48]; memcpy(k0, key, 48); k0[0] = (uint8_t)r; long g = hfind(k0); barg = (g >= 0) ? HA[g] : barg; }
  }
  hput(key, best, barg);
  return best;
}

/* write the policy tree in P4 preorder format and sum its exact value */
static FILE *OUT; static u128 TVAL;
static void dumptree(int8_t *d, int r) {
  if (r == 0) { TVAL += leaf(d); return; }
  uint8_t key[48]; int perm[10]; canon(d, key + 1, perm);
  key[0] = (uint8_t)(r <= R0 ? r : (r | 0xA0));
  long f = hfind(key); int i = 0, j = 1;
  if (r > R0 && (f < 0 || HA[f] == 255 || HV[f] != 0)) { key[0] = (uint8_t)r; f = hfind(key); }
  if (f >= 0 && HA[f] != 255) { int p = HA[f]; i = perm[PI[p]]; j = perm[PJ[p]]; }
  if (OUT) fputc(28 + i * K + j, OUT);
  int q = PID[i][j], s = i < j ? 1 : -1;
  d[q] += s; dumptree(d, r - 1); d[q] -= 2 * s; dumptree(d, r - 1); d[q] += s;
}

int main(int argc, char **argv) {
  if (argc < 6 + NFEAT) { fprintf(stderr, "usage: evo K N R0 BEAMTOP BEAMW w0..w%d [seed] [out.dat]\n", NFEAT - 1); return 1; }
  KIND = 0; K = atoi(argv[1]); N = atoi(argv[2]); R0 = atoi(argv[3]); BEAMTOP = atoi(argv[4]); BEAMW = atoi(argv[5]);
  for (int k = 0; k < NFEAT; k++) WT[k] = atof(argv[6 + k]);
  if (argc > 6 + NFEAT) GSEED = strtoull(argv[6 + NFEAT], 0, 10);
  MODE = 4; DEPTH = N;
  if (getenv("EVO_REP")) REPD = atoi(getenv("EVO_REP"));
  if (getenv("EVO_REPB")) REPB = strtoull(getenv("EVO_REPB"), 0, 10);
  init_pairs(); init_binom(); KL = NP + 1; hinit(1 << 20);
  if (getenv("EVO_MEMO_IN")) memo_load(getenv("EVO_MEMO_IN"));
  int8_t d[45] = {0};
  u64 fail = greedy(d, N);
  if (getenv("EVO_MEMO_OUT")) memo_dump(getenv("EVO_MEMO_OUT"));
  double frac = (double)fail / (double)((u64)1 << N);
  unsigned long long fr = 0; for (int r = 0; r < 40; r++) fr += FAILN[r];
  printf("SCORE %.9f fail=%llu nodes=%llu vbtnodes=%llu failnodes=%llu rep=%llu/%llu\n", frac, (unsigned long long)fail, (unsigned long long)GNODES, (unsigned long long)VBTN, fr, (unsigned long long)REPOK, (unsigned long long)REPTRY);
  if (fail == 0 && argc > 7 + NFEAT) {
    OUT = fopen(argv[7 + NFEAT], "wb"); int8_t d2[45] = {0}; TVAL = 0; dumptree(d2, N); fclose(OUT);
    u128 vb = vbound(d, N);
    printf("TREE value=%llu vb=%llu %s\n", (unsigned long long)TVAL, (unsigned long long)vb, TVAL == vb ? "VB-ATTAINED" : "MISMATCH");
  }
  return 0;
}
