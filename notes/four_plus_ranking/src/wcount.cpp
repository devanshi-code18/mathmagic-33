// kpoly.cpp: Math Magic #33, ranking objective, K players, values as polynomials in the likelihood ratio.
//
// Leaf weight max_s P(results|s) = p^{(N+S*)/2} q^{(N-S*)/2}, S* = max_s S_s(d).  With w = p/q > 1:
//   P_R(K,N) = (1/K!) sum_i F(0,N)[i] p^i q^{N-i},
// where F(d,r) is the leaf-count vector of the subtree: F(d,r)[i] = #leaves whose S* equals S*(d) - r + 2i.
// A strategy is optimal at w iff it maximises G(w) = sum_i F[i] w^i.  We look, at every state, for a move whose
// G dominates every other move's G for ALL w > 1 (then the optimum is p-independent there).
//   SD:   tail sums T[i] = sum_{k>=i} F[k] dominate componentwise (stochastic dominance of S*; strongest form).
//   POLY: no SD, but G_a - G_b >= 0 on w > 1, shown by nonnegative coefficients after w = 1 + t.
//   CROSS: no move dominates; some pair provably crosses (value is p-dependent at this state).
//   UNRES: not decided by the sign tests (written out for an exact Sturm check).
// States: d (net wins), canonical under player relabelling and reversal d -> -d. Layers L_k: |d|_1 = k.
// Round r uses layers k <= Nmax - r; F(0,r) is the optimum for N = r.  All integer arithmetic.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>
#include <functional>
using namespace std;
static int NTH = 16;
static mutex g_mu;
template <class F> static void pfor(long n, long chunk, F f) {  // f(i, tid)
  atomic<long> nx(0); vector<thread> ts;
  for (int t = 0; t < NTH; t++) ts.emplace_back([&, t]() { for (;;) { long a = nx.fetch_add(chunk); if (a >= n) break;
    long b = min(n, a + chunk); for (long i = a; i < b; i++) f(i, t); } });
  for (auto& x : ts) x.join();
}
template <class TT> static void psort(vector<TT>& v) {  // parallel chunk sort + merge
  long n = (long)v.size(); int T = NTH; if (n < 1000000) { sort(v.begin(), v.end()); return; }
  vector<long> b(T + 1); for (int t = 0; t <= T; t++) b[t] = n * t / T;
  { vector<thread> ts; for (int t = 0; t < T; t++) ts.emplace_back([&, t]() { sort(v.begin() + b[t], v.begin() + b[t + 1]); }); for (auto& x : ts) x.join(); }
  for (int w = 1; w < T; w *= 2) { vector<thread> ts;
    for (int t = 0; t + w < T; t += 2 * w) { int e = min(T, t + 2 * w); ts.emplace_back([&, t, w, e]() { inplace_merge(v.begin() + b[t], v.begin() + b[t + w], v.begin() + b[e]); }); }
    for (auto& x : ts) x.join(); }
}
typedef uint64_t u64; typedef int64_t i64; typedef __int128 i128; typedef unsigned __int128 KT;

static int K, P, NO, B, OFFV;
static vector<array<int,2>> prs;
static vector<vector<int8_t>> sig;         // [order][pair]
static int G;
static vector<vector<int>> gsrc;            // d'[m] = gsg[g][m] * d[gsrc[g][m]]
static vector<vector<int8_t>> gsg;
static vector<vector<int>> gord, gpair;   // order and pair permutations of group element g
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static long rss_mb() { FILE* f = fopen("/proc/self/status", "r"); char l[256]; long v = -1;
  while (fgets(l, sizeof l, f)) if (!strncmp(l, "VmRSS:", 6)) { v = atol(l + 6) / 1024; break; } fclose(f); return v; }

static inline KT pack(const int* d) { KT k = 0; for (int m = 0; m < P; m++) k = (k << B) | (KT)(d[m] + OFFV); return k; }
static inline void unpack(KT k, int* d) { for (int m = P - 1; m >= 0; m--) { d[m] = (int)(k & (((KT)1 << B) - 1)) - OFFV; k >>= B; } }
static inline KT canon(const int* d) {
  KT best = ~(KT)0;
  for (int g = 0; g < G; g++) {
    const int* s = gsrc[g].data(); const int8_t* sg = gsg[g].data();
    KT k = 0; int m = 0;
    // early exit: compare prefix with best
    for (; m < P; m++) {
      k = (k << B) | (KT)(sg[m] * d[s[m]] + OFFV);
      int sh = B * (P - 1 - m);
      if (k > (best >> sh)) break;
    }
    if (m == P && k < best) best = k;
  }
  return best;
}

static void setup(int K_) {
  K = K_; P = K * (K - 1) / 2; B = 128 / P; if (B > 20) B = 20; OFFV = 1 << (B - 1);
  int idx[8][8];
  for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) { idx[i][j] = (int)prs.size(); prs.push_back({i, j}); }
  vector<int> pm(K); iota(pm.begin(), pm.end(), 0);
  vector<vector<int>> perms;
  do perms.push_back(pm); while (next_permutation(pm.begin(), pm.end()));
  NO = (int)perms.size();
  for (auto& s : perms) { vector<int> pos(K); for (int r = 0; r < K; r++) pos[s[r]] = r;
    vector<int8_t> v(P); for (int m = 0; m < P; m++) v[m] = pos[prs[m][0]] < pos[prs[m][1]] ? 1 : -1; sig.push_back(v); }
  // group: pi in S_K (player i -> pi[i]) times reversal
  for (auto& pi : perms) for (int rev = 0; rev < 2; rev++) {
    vector<int> src(P); vector<int8_t> sg(P);
    for (int m = 0; m < P; m++) { int i = prs[m][0], j = prs[m][1]; int a = pi[i], b = pi[j];
      int s = rev ? -1 : 1; if (a > b) { swap(a, b); s = -s; } src[idx[a][b]] = m; sg[idx[a][b]] = (int8_t)s; }
    gsrc.push_back(src); gsg.push_back(sg);
    vector<int> pmap(P); for (int m = 0; m < P; m++) { int x = pi[prs[m][0]], y = pi[prs[m][1]]; if (x > y) swap(x, y); pmap[m] = idx[x][y]; }
    vector<int> omap(NO);
    for (int o = 0; o < NO; o++) { vector<int> t(K); for (int r = 0; r < K; r++) t[r] = pi[perms[o][r]]; if (rev) reverse(t.begin(), t.end());
      omap[o] = (int)(find(perms.begin(), perms.end(), t) - perms.begin()); }
    gord.push_back(omap); gpair.push_back(pmap);
  }
  G = (int)gsrc.size();
}

struct Layer { vector<KT> keys; long find(KT k) const { auto it = lower_bound(keys.begin(), keys.end(), k);
  if (it == keys.end() || *it != k) return -1; return it - keys.begin(); } };

static int smax_mask(const int* d, int& smax, vector<char>& isml) {
  smax = INT_MIN;
  vector<int> S(NO);
  for (int s = 0; s < NO; s++) { int v = 0; for (int m = 0; m < P; m++) v += sig[s][m] * d[m]; S[s] = v; smax = max(smax, v); }
  int c = 0; for (int s = 0; s < NO; s++) { isml[s] = (S[s] == smax); c += isml[s]; }
  return c;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: kwin K Nmax threads outdir a b Rmax\n"); return 1; }
  setup(atoi(argv[1])); int Nmax = atoi(argv[2]);
  int th = argc > 3 ? atoi(argv[3]) : 16; NTH = th;
  string outdir = argc > 4 ? argv[4] : "out"; int dump = 0; u64 RA = atoll(argv[5]), RB = atoll(argv[6]); int Rmax = atoi(argv[7]); int cls = argc > 8 ? atoi(argv[8]) : 0; int onpath = argc > 9 ? atoi(argv[9]) : 0;
  if (Nmax > 58) { fprintf(stderr, "Nmax <= 58 (int128 sign tests)\n"); return 1; }
  if (Nmax - 1 > OFFV - 1) { fprintf(stderr, "coordinate range too small for B=%d\n", B); return 1; }
  string cmd = "mkdir -p " + outdir; if (system(cmd.c_str())) {}
  double t0 = now();
  int LMAX = max(0, Nmax - 2);   // layers with lookups: states at k <= Nmax-2 (r >= 2), children up to Nmax-1
  vector<Layer> L(LMAX + 2);
  { int z[16] = {0}; L[0].keys.push_back(pack(z)); }
  for (int k = 1; k <= LMAX + 1; k++) {
    vector<vector<KT>> loc(th);
    const auto& prev = L[k - 1].keys;
    pfor((long)prev.size(), 1024, [&](long i, int tid) {
      int d[16], e[16]; unpack(prev[i], d); auto& out = loc[tid];
      for (int m = 0; m < P; m++) for (int s = -1; s <= 1; s += 2) {
        if (d[m] * s < 0) continue;  // must increase |d_m|
        memcpy(e, d, sizeof(int) * P); e[m] += s; out.push_back(canon(e));
      }
    });
    vector<KT>& ks = L[k].keys; size_t tot = 0; for (auto& v : loc) tot += v.size(); ks.reserve(tot);
    for (auto& v : loc) { ks.insert(ks.end(), v.begin(), v.end()); vector<KT>().swap(v); }
    psort(ks); ks.erase(unique(ks.begin(), ks.end()), ks.end()); ks.shrink_to_fit();
  }
  size_t totst = 0; for (int k = 0; k <= LMAX + 1; k++) totst += L[k].keys.size();
  fprintf(stderr, "K=%d layers 0..%d: %zu states (%.1fs, rss %ld MB)\n", K, LMAX + 1, totst, now() - t0, rss_mb());
  // count canonical windows W_{r-1} (orders with D_s <= r-1, canonical under relabelling + reversal) over layers k <= M
  (void)dump; (void)RA; (void)RB;
  int Rm = Rmax;
  vector<vector<string>> seen(Rm + 1);
  for (int k = 0; k <= LMAX + 1; k++) {
    size_t n = L[k].keys.size();
    vector<vector<vector<string>>> loc(th, vector<vector<string>>(Rm + 1));
    pfor((long)n, 1024, [&](long i, int tid) { int d[16]; unpack(L[k].keys[i], d); vector<int> S(NO); int smax = INT_MIN;
      for (int s = 0; s < NO; s++) { int v = 0; for (int m = 0; m < P; m++) v += sig[s][m] * d[m]; S[s] = v; smax = max(smax, v); }
      for (int r = 1; r <= Rm; r++) { string best, c(NO, 0);
        for (int g = 0; g < G; g++) { for (int s = 0; s < NO; s++) { int D = (smax - S[s]) / 2; c[gord[g][s]] = (char)(D <= r - 1 ? D : 127); }
          if (best.empty() || c < best) best = c; }
        loc[tid][r].push_back(best); } });
    printf("k %d", k);
    for (int r = 1; r <= Rm; r++) { for (auto& v : loc) seen[r].insert(seen[r].end(), v[r].begin(), v[r].end());
      sort(seen[r].begin(), seen[r].end()); seen[r].erase(unique(seen[r].begin(), seen[r].end()), seen[r].end()); printf(" r%d:%zu", r, seen[r].size()); }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
