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
using namespace std;
static int NTH = 16;
static mutex g_mu;
template <class F> static void pfor(long n, long chunk, F f) {  // f(i, tid)
  atomic<long> nx(0); vector<thread> ts;
  for (int t = 0; t < NTH; t++) ts.emplace_back([&, t]() { for (;;) { long a = nx.fetch_add(chunk); if (a >= n) break;
    long b = min(n, a + chunk); for (long i = a; i < b; i++) f(i, t); } });
  for (auto& x : ts) x.join();
}
static void psort(vector<uint64_t>& v) {  // parallel chunk sort + merge
  long n = (long)v.size(); int T = NTH; if (n < 1000000) { sort(v.begin(), v.end()); return; }
  vector<long> b(T + 1); for (int t = 0; t <= T; t++) b[t] = n * t / T;
  { vector<thread> ts; for (int t = 0; t < T; t++) ts.emplace_back([&, t]() { sort(v.begin() + b[t], v.begin() + b[t + 1]); }); for (auto& x : ts) x.join(); }
  for (int w = 1; w < T; w *= 2) { vector<thread> ts;
    for (int t = 0; t + w < T; t += 2 * w) { int e = min(T, t + 2 * w); ts.emplace_back([&, t, w, e]() { inplace_merge(v.begin() + b[t], v.begin() + b[t + w], v.begin() + b[e]); }); }
    for (auto& x : ts) x.join(); }
}
typedef uint64_t u64; typedef int64_t i64; typedef __int128 i128;

static int K, P, NO, B, OFFV;
static vector<array<int,2>> prs;
static vector<vector<int8_t>> sig;         // [order][pair]
static int G;
static vector<vector<int>> gsrc;            // d'[m] = gsg[g][m] * d[gsrc[g][m]]
static vector<vector<int8_t>> gsg;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static long rss_mb() { FILE* f = fopen("/proc/self/status", "r"); char l[256]; long v = -1;
  while (fgets(l, sizeof l, f)) if (!strncmp(l, "VmRSS:", 6)) { v = atol(l + 6) / 1024; break; } fclose(f); return v; }

static inline u64 pack(const int* d) { u64 k = 0; for (int m = 0; m < P; m++) k = (k << B) | (u64)(d[m] + OFFV); return k; }
static inline void unpack(u64 k, int* d) { for (int m = P - 1; m >= 0; m--) { d[m] = (int)(k & ((1ULL << B) - 1)) - OFFV; k >>= B; } }
static inline u64 canon(const int* d) {
  u64 best = ~0ULL;
  for (int g = 0; g < G; g++) {
    const int* s = gsrc[g].data(); const int8_t* sg = gsg[g].data();
    u64 k = 0; int m = 0;
    // early exit: compare prefix with best
    for (; m < P; m++) {
      k = (k << B) | (u64)(sg[m] * d[s[m]] + OFFV);
      int sh = B * (P - 1 - m);
      if (k > (best >> sh)) break;
    }
    if (m == P && k < best) best = k;
  }
  return best;
}

static void setup(int K_) {
  K = K_; P = K * (K - 1) / 2; B = 64 / P; OFFV = 1 << (B - 1);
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
  }
  G = (int)gsrc.size();
}

struct Layer { vector<u64> keys; long find(u64 k) const { auto it = lower_bound(keys.begin(), keys.end(), k);
  if (it == keys.end() || *it != k) return -1; return it - keys.begin(); } };

static int smax_mask(const int* d, int& smax, vector<char>& isml) {
  smax = INT_MIN;
  vector<int> S(NO);
  for (int s = 0; s < NO; s++) { int v = 0; for (int m = 0; m < P; m++) v += sig[s][m] * d[m]; S[s] = v; smax = max(smax, v); }
  int c = 0; for (int s = 0; s < NO; s++) { isml[s] = (S[s] == smax); c += isml[s]; }
  return c;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: kpoly K Nmax [threads] [outdir] [dumpmask 0/1]\n"); return 1; }
  setup(atoi(argv[1])); int Nmax = atoi(argv[2]);
  int th = argc > 3 ? atoi(argv[3]) : 16; NTH = th;
  string outdir = argc > 4 ? argv[4] : "out"; int dump = argc > 5 ? atoi(argv[5]) : 0;  // argv[6]: last r computed
  if (Nmax > 58) { fprintf(stderr, "Nmax <= 58 (int128 sign tests)\n"); return 1; }
  if (Nmax - 1 > OFFV - 1) { fprintf(stderr, "coordinate range too small for B=%d\n", B); return 1; }
  string cmd = "mkdir -p " + outdir; if (system(cmd.c_str())) {}
  double t0 = now();
  int LMAX = max(0, Nmax - 2);   // layers with lookups: states at k <= Nmax-2 (r >= 2), children up to Nmax-1
  vector<Layer> L(LMAX + 2);
  { int z[16] = {0}; L[0].keys.push_back(pack(z)); }
  for (int k = 1; k <= LMAX + 1; k++) {
    vector<vector<u64>> loc(th);
    const auto& prev = L[k - 1].keys;
    pfor((long)prev.size(), 1024, [&](long i, int tid) {
      int d[16], e[16]; unpack(prev[i], d); auto& out = loc[tid];
      for (int m = 0; m < P; m++) for (int s = -1; s <= 1; s += 2) {
        if (d[m] * s < 0) continue;  // must increase |d_m|
        memcpy(e, d, sizeof(int) * P); e[m] += s; out.push_back(canon(e));
      }
    });
    vector<u64>& ks = L[k].keys; size_t tot = 0; for (auto& v : loc) tot += v.size(); ks.reserve(tot);
    for (auto& v : loc) { ks.insert(ks.end(), v.begin(), v.end()); vector<u64>().swap(v); }
    psort(ks); ks.erase(unique(ks.begin(), ks.end()), ks.end()); ks.shrink_to_fit();
  }
  size_t totst = 0; for (int k = 0; k <= LMAX + 1; k++) totst += L[k].keys.size();
  fprintf(stderr, "K=%d layers 0..%d: %zu states (%.1fs, rss %ld MB)\n", K, LMAX + 1, totst, now() - t0, rss_mb());
  // child tables for layers 0..LMAX: ch[k][i*2P + 2m + o] (o=0: i beats j, o=1: j beats i); up bit in dl
  vector<vector<uint32_t>> ch(LMAX + 1); vector<vector<uint32_t>> dl(LMAX + 1);
  for (int k = 0; k <= LMAX; k++) {
    size_t n = L[k].keys.size(); ch[k].resize(n * 2 * P); dl[k].resize(n);
    pfor((long)n, 256, [&](long i, int) {
      int d[16], e[16]; unpack(L[k].keys[i], d); vector<char> isml(NO); int smax; smax_mask(d, smax, isml);
      uint32_t bits = 0;
      for (int m = 0; m < P; m++) for (int o = 0; o < 2; o++) {
        int s = o ? -1 : 1; memcpy(e, d, sizeof(int) * P); e[m] += s;
        int kk = k + ((d[m] * s >= 0) ? 1 : -1); long id = L[kk].find(canon(e));
        if (id < 0) { fprintf(stderr, "missing child\n"); exit(2); }
        ch[k][i * 2 * P + 2 * m + o] = (uint32_t)id;
        bool up = false; for (int t = 0; t < NO; t++) if (isml[t] && sig[t][m] == s) { up = true; break; }
        if (up) bits |= 1u << (2 * m + o);
      }
      dl[k][i] = bits;
    });
  }
  fprintf(stderr, "child tables done (%.1fs, rss %ld MB)\n", now() - t0, rss_mb());
  // ---------- envelope DP: value(d,r)(w) = max over a finite set S(d,r) of leaf-count polynomials ----------
  struct LV { vector<u64> main; vector<uint16_t> cnt; vector<uint32_t> xi; vector<uint32_t> xo; vector<u64> xp; };
  // poly length for round r is r+1; extra polys of state i: xp[xo[j] ...], j = index of i in xi (sorted)
  int KMAX1 = Nmax - 1;
  vector<LV> cur(KMAX1 + 1);
  for (int k = 0; k <= min(KMAX1, LMAX + 1); k++) {
    size_t n = L[k].keys.size(); cur[k].main.resize(n * 2); cur[k].cnt.assign(n, 1);
    pfor((long)n, 1024, [&](long i, int) {
      int d[16]; unpack(L[k].keys[i], d); vector<char> isml(NO); int smax; int c = smax_mask(d, smax, isml);
      bool sep = false;
      if (c >= 2) for (int m = 0; m < P && !sep; m++) { bool a = false, b = false;
        for (int t = 0; t < NO; t++) if (isml[t]) { if (sig[t][m] > 0) a = true; else b = true; } sep = a && b; }
      cur[k].main[2 * i] = sep ? 0 : 1; cur[k].main[2 * i + 1] = sep ? 2 : 1;
    });
  }
  FILE* fres = fopen((outdir + "/env_K" + to_string(K) + ".txt").c_str(), "w");
  FILE* fbad = fopen((outdir + "/pdep_K" + to_string(K) + ".txt").c_str(), "w");
  fprintf(fres, "K %d N 1 count 1 | 0 2\n", K); fflush(fres);
  static i128 C[64][64]; for (int i = 0; i < 64; i++) { C[i][0] = 1; for (int j = 1; j <= i; j++) C[i][j] = C[i - 1][j - 1] + (j < i ? C[i - 1][j] : 0); }
  int Rstop = argc > 6 ? atoi(argv[6]) : Nmax;
  for (int r = 2; r <= Rstop; r++) {
    int KM = Nmax - r; vector<LV> nxt(KM + 1);
    long tot1 = 0, totm = 0, unk_pairs = 0; long maxc = 0;
    for (int k = 0; k <= KM; k++) {
      size_t n = L[k].keys.size(); nxt[k].main.assign(n * (r + 1), 0); nxt[k].cnt.assign(n, 1);
      vector<vector<pair<uint32_t, vector<u64>>>> ext(th);   // per thread: (state, extra polys concatenated)
      vector<array<long, 4>> stA(th, array<long, 4>{0, 0, 0, 0});
      vector<uint16_t> masks(dump ? n : 0);
      pfor((long)n, 256, [&](long i, int tid) {
        uint32_t bits = dl[k][i]; int dd[16]; unpack(L[k].keys[i], dd);
        vector<vector<u64>> cand; vector<uint16_t> cmask;
        for (int m = 0; m < P; m++) {
          vector<const u64*> Sp[2]; int ns[2]; int shs[2];
          for (int o = 0; o < 2; o++) {
            int s = o ? -1 : 1; uint32_t id = ch[k][i * 2 * P + 2 * m + o];
            int kk = k + ((dd[m] * s >= 0) ? 1 : -1);
            const LV& cv = cur[kk]; shs[o] = (bits >> (2 * m + o)) & 1;
            Sp[o].push_back(&cv.main[(size_t)id * r]); ns[o] = 1;
            if (cv.cnt[id] > 1) {
              size_t j = lower_bound(cv.xi.begin(), cv.xi.end(), id) - cv.xi.begin();
              for (int z = 1; z < cv.cnt[id]; z++) { Sp[o].push_back(&cv.xp[cv.xo[j] + (size_t)(z - 1) * r]); ns[o]++; }
            }
          }
          for (int a = 0; a < ns[0]; a++) for (int b = 0; b < ns[1]; b++) {
            vector<u64> pm(r + 1, 0);
            for (int t = 0; t < r; t++) { pm[t + shs[0]] += Sp[0][a][t]; pm[t + shs[1]] += Sp[1][b][t]; }
            bool dup = false;
            for (size_t c = 0; c < cand.size(); c++) if (cand[c] == pm) { cmask[c] |= 1 << m; dup = true; break; }
            if (!dup) { cand.push_back(pm); cmask.push_back(1 << m); }
          }
        }
        int nc = (int)cand.size();
        vector<vector<i64>> T(nc, vector<i64>(r + 2, 0));
        for (int c = 0; c < nc; c++) for (int t = r; t >= 0; t--) T[c][t] = T[c][t + 1] + (i64)cand[c][t];
        vector<char> dead(nc, 0);
        vector<i128> cc(r + 1);
        for (int a = 0; a < nc; a++) for (int b = 0; b < nc; b++) if (a != b && !dead[a] && !dead[b]) {
          // is b >= a on w > 1 ?  SD first
          bool ge = true; for (int t = 0; t <= r; t++) if (T[b][t] < T[a][t]) { ge = false; break; }
          if (!ge) {
            for (int j = 0; j < r; j++) { i128 s = 0; for (int ii = j; ii < r; ii++) s += (i128)(T[b][ii + 1] - T[a][ii + 1]) * C[ii][j]; cc[j] = s; }
            ge = true; for (int j = 0; j < r; j++) if (cc[j] < 0) { ge = false; break; }
          }
          if (ge) dead[a] = 1;
        }
        vector<int> alive; for (int c = 0; c < nc; c++) if (!dead[c]) alive.push_back(c);
        if (alive.size() > 65535) { fprintf(stderr, "too many polys\n"); exit(3); }
        memcpy(&nxt[k].main[(size_t)i * (r + 1)], cand[alive[0]].data(), sizeof(u64) * (r + 1));
        nxt[k].cnt[i] = (uint16_t)alive.size();
        if (dump) { uint16_t mk = 0; for (int c : alive) mk |= cmask[c]; masks[i] = mk; }
        if (alive.size() > 1) {
          vector<u64> ex; for (size_t z = 1; z < alive.size(); z++) ex.insert(ex.end(), cand[alive[z]].begin(), cand[alive[z]].end());
          ext[tid].push_back({(uint32_t)i, ex});
          stA[tid][1]++; stA[tid][2] = max(stA[tid][2], (long)alive.size());
          lock_guard<mutex> lk(g_mu);
          fprintf(fbad, "r %d k %d d", r, k); for (int m = 0; m < P; m++) fprintf(fbad, " %d", dd[m]);
          for (int c : alive) { fprintf(fbad, " | mask %d :", cmask[c]); for (int t = 0; t <= r; t++) fprintf(fbad, " %llu", (unsigned long long)cand[c][t]); }
          fprintf(fbad, "\n");
        } else stA[tid][0]++;
      });
      // assemble extras
      vector<pair<uint32_t, vector<u64>>> all;
      for (auto& v : ext) for (auto& x : v) all.push_back(move(x));
      sort(all.begin(), all.end(), [](const pair<uint32_t, vector<u64>>& a, const pair<uint32_t, vector<u64>>& b) { return a.first < b.first; });
      for (auto& x : all) { nxt[k].xi.push_back(x.first); nxt[k].xo.push_back((uint32_t)nxt[k].xp.size()); nxt[k].xp.insert(nxt[k].xp.end(), x.second.begin(), x.second.end()); }
      for (int t = 0; t < th; t++) { tot1 += stA[t][0]; totm += stA[t][1]; maxc = max(maxc, stA[t][2]); }
      if (dump) {
        string fn = outdir + "/mask_K" + to_string(K) + "_r" + to_string(r) + "_k" + to_string(k) + ".bin";
        FILE* f = fopen(fn.c_str(), "wb"); fwrite(L[k].keys.data(), 8, n, f); fwrite(masks.data(), 2, n, f); fclose(f);
      }
    }
    fflush(fbad);
    // root
    const LV& R0 = nxt[0];
    fprintf(fres, "K %d N %d count %d", K, r, (int)R0.cnt[0]);
    fprintf(fres, " |"); for (int t = 0; t <= r; t++) fprintf(fres, " %llu", (unsigned long long)R0.main[t]);
    for (int z = 1; z < R0.cnt[0]; z++) { fprintf(fres, " |"); for (int t = 0; t <= r; t++) fprintf(fres, " %llu", (unsigned long long)R0.xp[R0.xo[0] + (size_t)(z - 1) * (r + 1) + t]); }
    fprintf(fres, "\n"); fflush(fres);
    fprintf(stderr, "r=%d: single %ld multi %ld maxset %ld root count %d (%.1fs, rss %ld MB)\n", r, tot1, totm, maxc, (int)R0.cnt[0], now() - t0, rss_mb());
    (void)unk_pairs;
    cur.swap(nxt);
  }
  fclose(fres); fclose(fbad);
  return 0;
}
