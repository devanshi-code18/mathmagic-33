// merge.cpp -- exact f for merging two chains (width-2 posets), specialized state = (lo_i, hi_i) per a_i.
// pos_i = #b below a_i, lo_i <= pos_i <= hi_i, pos nondecreasing. Compare a_i vs b_j legal iff lo_i < j <= hi_i.
// Build: g++ -O3 -march=native -std=c++17 -o merge merge.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static int P, Q;
struct St { uint8_t lo[32], hi[32]; };
static inline u64 mix(u64 h) { h ^= h >> 31; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 29; h *= 0x94D049BB133111EBull; h ^= h >> 32; return h; }
static void closure(St &s) {
  for (int i = 1; i < P; i++) if (s.lo[i] < s.lo[i - 1]) s.lo[i] = s.lo[i - 1];
  for (int i = P - 2; i >= 0; i--) if (s.hi[i] > s.hi[i + 1]) s.hi[i] = s.hi[i + 1];
}
static void canon(const St &s, St &c) {  // min of state and its dual (reverse both chains)
  St r; for (int i = 0; i < P; i++) { r.lo[P - 1 - i] = Q - s.hi[i]; r.hi[P - 1 - i] = Q - s.lo[i]; }
  int cmp = 0;
  for (int i = 0; i < P && !cmp; i++) { if (s.lo[i] != r.lo[i]) cmp = s.lo[i] < r.lo[i] ? -1 : 1; else if (s.hi[i] != r.hi[i]) cmp = s.hi[i] < r.hi[i] ? -1 : 1; }
  c = (cmp <= 0) ? s : r;
}
static void fpr(const St &c, u64 &h1, u64 &h2) {
  u64 a = 0x243F6A8885A308D3ull, b = 0x13198A2E03707344ull;
  for (int i = 0; i < P; i++) { u64 v = c.lo[i] | ((u64)c.hi[i] << 8) | ((u64)i << 16); a = mix(a ^ v) + 0x9E3779B97F4A7C15ull; b = mix(b + v * 0xC2B2AE3D27D4EB4Full) ^ (b >> 13); }
  h1 = a; h2 = b | 1;
}
struct Ent { u64 fp; uint8_t lb, ub; };
static Ent *Tab; static u64 TM, tcount = 0, TCAP;
static Ent *lookup(const St &c, bool create) {
  u64 h1, h2; fpr(c, h1, h2);
  u64 h = h1 & TM;
  while (true) {
    Ent &e = Tab[h];
    if (e.fp == 0) { if (!create || tcount * 10 > TCAP * 9) return nullptr; e.fp = h2; e.lb = 0; e.ub = 255; tcount++; return &e; }
    if (e.fp == h2) return &e;
    h = (h + 1) & TM;
  }
}
static inline int flog2(u128 x) { u64 hi = (u64)(x >> 64); return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((u64)x); }
// counts: e and N[i][j] = #(pos_i <= j-1) for legal (i,j)
static u128 counts(const St &s, u128 N[32][33]) {
  static u128 fw[32][33], bw[32][33];
  for (int v = 0; v <= Q; v++) fw[0][v] = (v >= s.lo[0] && v <= s.hi[0]) ? 1 : 0;
  for (int i = 1; i < P; i++) { u128 acc = 0; for (int v = 0; v <= Q; v++) { acc += fw[i - 1][v]; fw[i][v] = (v >= s.lo[i] && v <= s.hi[i]) ? acc : 0; } }
  for (int v = 0; v <= Q; v++) bw[P - 1][v] = 1;
  for (int i = P - 2; i >= 0; i--) { u128 acc = 0; for (int v = Q; v >= 0; v--) { acc += fw[i + 1][v] ? 0 : 0; } 
    // bw[i][v] = sum_{w >= v, w in [lo_{i+1},hi_{i+1}]} bw[i+1][w]
    acc = 0; for (int v = Q; v >= 0; v--) { if (v >= s.lo[i + 1] && v <= s.hi[i + 1]) acc += bw[i + 1][v]; bw[i][v] = acc; } }
  u128 e = 0; for (int v = 0; v <= Q; v++) e += fw[P - 1][v];
  if (N) for (int i = 0; i < P; i++) { u128 acc = 0; for (int j = 1; j <= Q; j++) { int v = j - 1; acc += fw[i][v] * bw[i][v]; N[i][j] = acc; } }
  return e;
}
static u64 nodes = 0;
static bool solve(const St &s0, int t) {
  if (t <= 0) return true;
  St s; canon(s0, s);
  Ent *E = lookup(s, true);
  Ent dummy{0, 0, 255}; if (!E) E = &dummy;
  if (E->lb >= t) return true;
  if (E->ub < t) return false;
  nodes++;
  static thread_local u128 Nst[64][32][33];
  u128 (*N)[33] = Nst[t];
  u128 e = counts(s, N);
  int ubv = flog2(e);
  if (ubv < t) { if (ubv < E->ub) E->ub = ubv; return false; }
  struct C { int i, j; u128 mn; };
  C cand[32 * 33]; int nc = 0; u128 best = 0;
  for (int i = 0; i < P; i++) for (int j = s.lo[i] + 1; j <= s.hi[i]; j++) {
    u128 x = N[i][j], mn = x < e - x ? x : e - x;
    if (mn > best) best = mn;
    cand[nc++] = {i, j, mn};
  }
  int ub1 = best ? 1 + flog2(best) : 0;
  if (ub1 < ubv) ubv = ub1;
  if (ubv < E->ub) E->ub = ubv;
  if (ubv < t) return false;
  u128 need = ((u128)1) << (t - 1);
  sort(cand, cand + nc, [](const C &x, const C &y) { return x.mn > y.mn; });
  for (int k = 0; k < nc && cand[k].mn >= need; k++) {
    int i = cand[k].i, j = cand[k].j;
    St lt = s, gt = s;  // lt: a_i < b_j ; gt: b_j < a_i
    for (int r = 0; r <= i; r++) if (lt.hi[r] > j - 1) lt.hi[r] = j - 1;
    for (int r = i; r < P; r++) if (gt.lo[r] < j) gt.lo[r] = j;
    bool small_lt = N[i][j] <= e - N[i][j];
    bool ok = small_lt ? (solve(lt, t - 1) && solve(gt, t - 1)) : (solve(gt, t - 1) && solve(lt, t - 1));
    if (ok) { if (t > E->lb) E->lb = t; return true; }
  }
  if (t - 1 < E->ub) E->ub = t - 1;
  return false;
}
int main(int argc, char **argv) {
  P = atoi(argv[1]); Q = atoi(argv[2]); int tb = argc > 3 ? atoi(argv[3]) : 26;
  TCAP = 1ull << tb; TM = TCAP - 1; Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  St s; for (int i = 0; i < P; i++) { s.lo[i] = 0; s.hi[i] = Q; }
  u128 e = counts(s, nullptr);
  int t = flog2(e);
  auto t0 = chrono::steady_clock::now();
  while (t > 0 && !solve(s, t)) t--;
  double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  double l2 = 0; { double x = (double)e; l2 = __builtin_log2(x); }
  printf("M(%d,%d) e=%.0f log2e=%.4f f=%d p+q-f=%d loss=%.4f nodes=%llu table=%llu time=%.1fs\n", P, Q, (double)e, l2, t, P + Q - t, l2 - t, nodes, tcount, el);
  return 0;
}
