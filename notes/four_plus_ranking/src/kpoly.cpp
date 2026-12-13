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
  string outdir = argc > 4 ? argv[4] : "out"; int dump = argc > 5 ? atoi(argv[5]) : 0;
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
  // round r = 1 values for layers 0..Nmax-1 (children of r=2 states); layers > LMAX need direct computation
  // F(d,1) = [0,2] if some move separates two MLEs else [1,1].
  int KMAX1 = Nmax - 1;
  vector<vector<u64>> cur(KMAX1 + 1); vector<vector<char>> taint(KMAX1 + 1);
  for (int k = 0; k <= min(KMAX1, LMAX + 1); k++) {
    size_t n = L[k].keys.size(); cur[k].resize(n * 2); taint[k].assign(n, 0);
    pfor((long)n, 1024, [&](long i, int) {
      int d[16]; unpack(L[k].keys[i], d); vector<char> isml(NO); int smax; int c = smax_mask(d, smax, isml);
      bool sep = false;
      if (c >= 2) for (int m = 0; m < P && !sep; m++) { bool a = false, b = false;
        for (int t = 0; t < NO; t++) if (isml[t]) { if (sig[t][m] > 0) a = true; else b = true; } sep = a && b; }
      cur[k][2 * i] = sep ? 0 : 1; cur[k][2 * i + 1] = sep ? 2 : 1;
    });
  }
  FILE* fres = fopen((outdir + "/F_K" + to_string(K) + ".txt").c_str(), "w");
  FILE* fbad = fopen((outdir + "/bad_K" + to_string(K) + ".txt").c_str(), "w");
  fprintf(fres, "K %d N 1 status UNIFORM F %llu %llu\n", K, (unsigned long long)cur[0][0], (unsigned long long)cur[0][1]);
  fflush(fres);
  // binomials for sign tests
  static i128 C[64][64]; for (int i = 0; i < 64; i++) { C[i][0] = 1; for (int j = 1; j <= i; j++) C[i][j] = C[i - 1][j - 1] + (j < i ? C[i - 1][j] : 0); }
  for (int r = 2; r <= Nmax; r++) {
    int KM = Nmax - r; vector<vector<u64>> nxt(KM + 1); vector<vector<char>> nt(KM + 1);
    long cnt[5] = {0, 0, 0, 0, 0};  // SD, POLY, CROSS, UNRES, single-poly-total
    long ntie = 0;
    for (int k = 0; k <= KM; k++) {
      size_t n = L[k].keys.size(); nxt[k].assign(n * (r + 1), 0); nt[k].assign(n, 0);
      vector<uint16_t> masks(dump ? n : 0);
      long lc[4] = {0, 0, 0, 0}, ltie = 0;
      vector<vector<u64>> PmA(th, vector<u64>(P * (r + 1))); vector<vector<i64>> TA(th, vector<i64>(P * (r + 2)));
      vector<vector<i128>> ccA(th, vector<i128>(r + 1)); vector<array<long, 4>> c4A(th, array<long, 4>{0, 0, 0, 0});
      {
        pfor((long)n, 256, [&](long i, int tid) {
          vector<u64>& Pm = PmA[tid]; vector<i64>& T = TA[tid]; vector<i128>& cc = ccA[tid]; auto& c4 = c4A[tid];
          uint32_t bits = dl[k][i]; char tt = 0; int dd[16]; unpack(L[k].keys[i], dd);
          for (int m = 0; m < P; m++) {
            u64* pm = &Pm[m * (r + 1)]; memset(pm, 0, sizeof(u64) * (r + 1));
            for (int o = 0; o < 2; o++) {
              int s = o ? -1 : 1; uint32_t id = ch[k][i * 2 * P + 2 * m + o];
              int d0 = dd[m];
              int kk = k + ((d0 * s >= 0) ? 1 : -1);
              const u64* cv = &cur[kk][(size_t)id * r]; int sh = (bits >> (2 * m + o)) & 1;
              for (int t = 0; t < r; t++) pm[t + sh] += cv[t];
              tt |= taint[kk][id];
            }
            i64* Tm = &T[m * (r + 2)]; Tm[r + 1] = 0; for (int t = r; t >= 0; t--) Tm[t] = Tm[t + 1] + (i64)pm[t];
          }
          // SD-maximal moves
          vector<int> maxm;
          for (int a = 0; a < P; a++) { bool dom = false;
            for (int b = 0; b < P && !dom; b++) if (b != a) { bool ge = true, gt = false; i64* Ta = &T[a * (r + 2)]; i64* Tb = &T[b * (r + 2)];
              for (int t = 0; t <= r; t++) { if (Tb[t] < Ta[t]) { ge = false; break; } if (Tb[t] > Ta[t]) gt = true; }
              if (ge && gt) dom = true; }
            if (!dom) maxm.push_back(a); }
          // distinct classes among maximal
          vector<int> cls;
          for (int a : maxm) { bool same = false; for (int c : cls) if (!memcmp(&Pm[a * (r + 1)], &Pm[c * (r + 1)], sizeof(u64) * (r + 1))) { same = true; break; } if (!same) cls.push_back(a); }
          int win = -1, status;
          if (cls.size() == 1) { win = cls[0]; status = 0; }
          else {
            // pairwise sign test: rel[a][b]: 1 = a>=b on w>1, -1 = a<b somewhere, 0 unknown
            int nc = (int)cls.size(); vector<int> rel(nc * nc, 1);
            for (int x = 0; x < nc; x++) for (int y = 0; y < nc; y++) if (x != y) {
              i64* Ta = &T[cls[x] * (r + 2)]; i64* Tb = &T[cls[y] * (r + 2)];
              // g1(w) = sum_{i=0}^{r-1} (Ta[i+1]-Tb[i+1]) w^i ; w = 1+t
              for (int j = 0; j < r; j++) { i128 s = 0; for (int ii = j; ii < r; ii++) s += (i128)(Ta[ii + 1] - Tb[ii + 1]) * C[ii][j]; cc[j] = s; }
              bool anyneg = false, anypos = false; int lo = -1, hi = -1;
              for (int j = 0; j < r; j++) { if (cc[j] < 0) anyneg = true; if (cc[j] > 0) anypos = true; if (cc[j] != 0) { if (lo < 0) lo = j; hi = j; } }
              if (!anyneg) rel[x * nc + y] = 1;
              else if ((lo >= 0 && cc[lo] < 0) || (hi >= 0 && cc[hi] < 0)) rel[x * nc + y] = -1;
              else rel[x * nc + y] = 0;
              (void)anypos;
            }
            int unk = 0;
            for (int x = 0; x < nc && win < 0; x++) { bool all = true, neg = false;
              for (int y = 0; y < nc; y++) if (y != x) { if (rel[x * nc + y] != 1) all = false; if (rel[x * nc + y] == -1) neg = true; }
              if (all) win = cls[x]; else if (!neg) unk = 1; }
            if (win >= 0) status = 1;
            else if (!unk) status = 2; else status = 3;
            if (win < 0) {
              // tentative: best at w -> 1+ (lexicographic on T from the bottom: compare g1 at w=1, then derivatives) -> use max of sum T
              int bx = 0; i128 bv = -1; for (int x = 0; x < nc; x++) { i128 s = 0; i64* Ta = &T[cls[x] * (r + 2)]; for (int t = 1; t <= r; t++) s += Ta[t]; if (s > bv) { bv = s; bx = x; } }
              win = cls[bx]; tt = 1;
              {
                lock_guard<mutex> lk(g_mu);
                int d[16]; unpack(L[k].keys[i], d);
                fprintf(fbad, "r %d status %s d", r, status == 2 ? "CROSS" : "UNRES"); for (int m = 0; m < P; m++) fprintf(fbad, " %d", d[m]);
                for (int x = 0; x < nc; x++) { fprintf(fbad, " | m%d", cls[x]); for (int t = 0; t <= r; t++) fprintf(fbad, " %llu", (unsigned long long)Pm[cls[x] * (r + 1) + t]); }
                fprintf(fbad, "\n"); fflush(fbad);
              }
            }
          }
          c4[status]++;
          u64* outp = &nxt[k][(size_t)i * (r + 1)]; memcpy(outp, &Pm[win * (r + 1)], sizeof(u64) * (r + 1));
          nt[k][i] = tt;
          uint16_t mk = 0; int nopt = 0;
          for (int m = 0; m < P; m++) if (!memcmp(&Pm[m * (r + 1)], outp, sizeof(u64) * (r + 1))) { mk |= 1 << m; nopt++; }
          if (dump) masks[i] = mk;
          (void)nopt;
        });
        for (int t = 0; t < th; t++) for (int z = 0; z < 4; z++) lc[z] += c4A[t][z];
      }
      for (int z = 0; z < 4; z++) cnt[z] += lc[z]; ntie += ltie;
      if (dump) {
        string fn = outdir + "/mask_K" + to_string(K) + "_r" + to_string(r) + "_k" + to_string(k) + ".bin";
        FILE* f = fopen(fn.c_str(), "wb"); fwrite(L[k].keys.data(), 8, n, f); fwrite(masks.data(), 2, n, f); fclose(f);
      }
    }
    // root
    const u64* F0 = &nxt[0][0];
    fprintf(fres, "K %d N %d status %s F", K, r, nt[0][0] ? "TAINTED" : "UNIFORM");
    for (int t = 0; t <= r; t++) fprintf(fres, " %llu", (unsigned long long)F0[t]); fprintf(fres, "\n"); fflush(fres);
    fprintf(stderr, "r=%d: SD %ld POLY %ld CROSS %ld UNRES %ld root %s (%.1fs, rss %ld MB)\n", r, cnt[0], cnt[1], cnt[2], cnt[3],
            nt[0][0] ? "TAINTED" : "UNIFORM", now() - t0, rss_mb());
    cur.swap(nxt); taint.swap(nt);
  }
  fclose(fres); fclose(fbad);
  return 0;
}
