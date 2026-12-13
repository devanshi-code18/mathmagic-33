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
  typedef unsigned __int128 u128;
  (void)dump;
  // margins (independent of r): MLE set Z; pair e has margin 0 if Z on both sides, else min D over the other side
  vector<vector<uint16_t>> mmk(LMAX + 2);
  auto Dvec = [&](long k, long i, vector<int>& D) { int d[16]; unpack(L[k].keys[i], d); int smax = INT_MIN; vector<int> S(NO);
    for (int s = 0; s < NO; s++) { int v = 0; for (int m = 0; m < P; m++) v += sig[s][m] * d[m]; S[s] = v; smax = max(smax, v); }
    for (int s = 0; s < NO; s++) D[s] = (smax - S[s]) / 2; };
  for (int k = 0; k <= LMAX + 1; k++) { size_t n = L[k].keys.size(); mmk[k].resize(n);
    pfor((long)n, 1024, [&](long i, int) { vector<int> D(NO); Dvec(k, i, D); int best = INT_MAX; vector<int> mg(P);
      for (int m = 0; m < P; m++) { bool zp = false, zn = false; for (int s = 0; s < NO; s++) if (D[s] == 0) { if (sig[s][m] > 0) zp = true; else zn = true; }
        int v; if (zp && zn) v = 0; else { v = INT_MAX; for (int s = 0; s < NO; s++) if ((sig[s][m] > 0) != zp) v = min(v, D[s]); }
        mg[m] = v; best = min(best, v); }
      uint16_t mk = 0; for (int m = 0; m < P; m++) if (mg[m] == best) mk |= 1 << m;
      if (cls >= 3) { mk = 0; for (int m = 0; m < P; m++) if (mg[m] != INT_MAX && mg[m] <= best + (cls - 2)) mk |= 1 << m; if (!mk) mk = (1 << P) - 1; }
      if (cls == 1 || cls == 2) {  // 1: adjacent in some MLE order; 2: separates an MLE from an order at D <= D2 (smallest positive D)
        mk = 0; int D2 = INT_MAX; for (int s = 0; s < NO; s++) if (D[s] > 0) D2 = min(D2, D[s]);
        for (int m = 0; m < P; m++) { int a0 = prs[m][0], b0 = prs[m][1]; bool ok = false;
          for (int s = 0; s < NO && !ok; s++) if (D[s] == 0) {
            if (cls == 1) { bool between = false; for (int c = 0; c < K && !between; c++) if (c != a0 && c != b0) {
                auto above = [&](int x, int y) { int mm = -1; for (int q = 0; q < P; q++) if ((prs[q][0] == x && prs[q][1] == y) || (prs[q][0] == y && prs[q][1] == x)) mm = q;
                  return prs[mm][0] == x ? sig[s][mm] > 0 : sig[s][mm] < 0; };
                if (above(c, a0) != above(c, b0)) between = true; }
              ok = !between; }
            else { for (int t = 0; t < NO && !ok; t++) if (D[t] <= D2 && sig[t][m] != sig[s][m]) ok = true; }
          }
          if (ok) mk |= 1 << m; } }
      mmk[k][i] = mk; }); }
  // scalar DP at ratio RA:RB; optimal masks for r = 2..Rmax
  vector<vector<u128>> cur(Nmax), curM(Nmax);
  for (int k = 0; k <= min(Nmax - 1, LMAX + 1); k++) { size_t n = L[k].keys.size(); cur[k].resize(n); curM[k].resize(n);
    pfor((long)n, 1024, [&](long i, int) { int d[16]; unpack(L[k].keys[i], d); vector<char> isml(NO); int smax; int c = smax_mask(d, smax, isml);
      bool sep = false; if (c >= 2) for (int m = 0; m < P && !sep; m++) { bool a = false, b = false;
        for (int t = 0; t < NO; t++) if (isml[t]) { if (sig[t][m] > 0) a = true; else b = true; } sep = a && b; }
      cur[k][i] = sep ? 2 * RA : RA + RB; curM[k][i] = cur[k][i]; }); }
  FILE* fo = fopen((outdir + "/win_K" + to_string(K) + "_" + to_string(RA) + "_" + to_string(RB) + "_c" + to_string(cls) + ".txt").c_str(), "w");
  // window analysis at round r over states (k,i) with filt(k,i) true, optimal masks optr[k][i]
  auto analyze = [&](int r, int KM, const vector<vector<uint16_t>>& opt, const function<bool(int, long)>& filt) {
      // window analysis
      int Lfound = -1;
      for (int Lw = 0; Lw <= r - 1 && Lfound < 0; Lw++) {
        struct Grp { uint16_t andm; long cnt; vector<pair<int, long>> ex; };
        vector<vector<pair<string, pair<uint16_t, pair<int, long>>>>> loc(th);
        for (int k = 0; k <= KM; k++) { size_t n = L[k].keys.size();
          pfor((long)n, 256, [&](long i, int tid) { if (!filt(k, i)) return; vector<int> D(NO); Dvec(k, i, D); string best, cand(NO, 0);
            vector<int> arg;
            for (int g = 0; g < G; g++) { for (int s = 0; s < NO; s++) cand[gord[g][s]] = (char)(D[s] <= Lw ? D[s] : 127);
              if (best.empty() || cand < best) { best = cand; arg.assign(1, g); } else if (cand == best) arg.push_back(g); }
            for (int g : arg) { uint16_t mk = 0; for (int m = 0; m < P; m++) if (opt[k][i] >> m & 1) mk |= 1 << gpair[g][m];
              loc[tid].push_back({best, {mk, {k, i}}}); } }); }
        vector<pair<string, pair<uint16_t, pair<int, long>>>> all; for (auto& v : loc) { all.insert(all.end(), v.begin(), v.end()); vector<pair<string, pair<uint16_t, pair<int, long>>>>().swap(v); }
        sort(all.begin(), all.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
        long ngroups = 0, nfail = 0; string wit; int bestpk = INT_MAX; string pairwit;
        for (size_t a = 0; a < all.size();) { size_t b = a; uint16_t am = 0xFFFF; while (b < all.size() && all[b].first == all[a].first) { am &= all[b].second.first; b++; }
          ngroups++;
          if (!am && Lw == r - 2) {  // pair witness with disjoint optimal sets, smallest max |d|_1
            for (size_t x = a; x < b && x < a + 200; x++) for (size_t y = x + 1; y < b && y < a + 200; y++)
              if (!(all[x].second.first & all[y].second.first)) { int pk = max(all[x].second.second.first, all[y].second.second.first);
                if (pk < bestpk) { bestpk = pk; pairwit.clear(); char buf[128];
                  for (size_t z : {x, y}) { int d[16]; unpack(L[all[z].second.second.first].keys[all[z].second.second.second], d);
                    pairwit += " [d"; for (int m = 0; m < P; m++) { snprintf(buf, sizeof buf, " %d", d[m]); pairwit += buf; }
                    snprintf(buf, sizeof buf, " opt(canon labels) %d]", (int)all[z].second.first); pairwit += buf; } } } }
          if (!am) { nfail++; if (wit.empty()) { char buf[256];
              for (size_t z = a; z < b && z < a + 6; z++) { int d[16]; unpack(L[all[z].second.second.first].keys[all[z].second.second.second], d);
                snprintf(buf, sizeof buf, " [d"); wit += buf; for (int m = 0; m < P; m++) { snprintf(buf, sizeof buf, " %d", d[m]); wit += buf; }
                snprintf(buf, sizeof buf, " opt %d]", (int)all[z].second.first); wit += buf; } } }
          a = b; }
        fprintf(fo, "r %d L %d groups %ld fail %ld%s%s\n", r, Lw, ngroups, nfail, nfail ? " witness" : "", wit.c_str()); fflush(fo);
        if (!pairwit.empty()) { fprintf(fo, "r %d L %d PAIRWITNESS N_min %d%s\n", r, Lw, bestpk + r, pairwit.c_str()); fflush(fo); }
        if (!nfail) Lfound = Lw;
      }
      fprintf(fo, "r %d minimal_window_L %d (relevant window r-1 = %d)\n", r, Lfound, r - 1); fflush(fo);
  };
  vector<vector<vector<uint16_t>>> optAll(Nmax + 1);
  for (int r = 2; r <= Nmax; r++) {
    int KM = Nmax - r; vector<vector<u128>> nxt(KM + 1), nxtM(KM + 1); vector<vector<uint16_t>> opt(KM + 1);
    for (int k = 0; k <= KM; k++) { size_t n = L[k].keys.size(); nxt[k].resize(n); nxtM[k].resize(n); opt[k].resize(n);
      pfor((long)n, 256, [&](long i, int) { uint32_t bits = dl[k][i]; int dd[16]; unpack(L[k].keys[i], dd); u128 best = 0; uint16_t mk = 0;
        for (int m = 0; m < P; m++) { u128 v = 0;
          for (int o = 0; o < 2; o++) { int s = o ? -1 : 1; uint32_t id = ch[k][i * 2 * P + 2 * m + o]; int kk = k + ((dd[m] * s >= 0) ? 1 : -1);
            v += (((bits >> (2 * m + o)) & 1) ? RA : RB) * cur[kk][id]; }
          if (v > best) { best = v; mk = (uint16_t)(1 << m); } else if (v == best) mk |= (uint16_t)(1 << m); }
        nxt[k][i] = best; opt[k][i] = mk;
        u128 bm = 0; for (int m = 0; m < P; m++) if (mmk[k][i] >> m & 1) { u128 v = 0;
          for (int o = 0; o < 2; o++) { int s = o ? -1 : 1; uint32_t id = ch[k][i * 2 * P + 2 * m + o]; int kk = k + ((dd[m] * s >= 0) ? 1 : -1);
            v += (((bits >> (2 * m + o)) & 1) ? RA : RB) * curM[kk][id]; }
          if (v > bm) bm = v; }
        nxtM[k][i] = bm; }); }
    // min-margin check
    long nst = 0, mmfail = 0; for (int k = 0; k <= KM; k++) for (size_t i = 0; i < L[k].keys.size(); i++) { nst++; if (!(opt[k][i] & mmk[k][i])) mmfail++; }
    { auto u128s = [](u128 x) { string t; if (!x) t = "0"; while (x) { t += char('0' + (int)(x % 10)); x /= 10; } reverse(t.begin(), t.end()); return t; };
      fprintf(fo, "ROOT N %d opt %s mmonly %s %s\n", r, u128s(nxt[0][0]).c_str(), u128s(nxtM[0][0]).c_str(), nxt[0][0] == nxtM[0][0] ? "EQUAL" : "LOSS"); }
    fprintf(fo, "r %d states %ld minmargin_fail %ld\n", r, nst, mmfail);
    if (cls == 9) {  // excess = min over optimal games of (margin - min margin); report max excess by N_min = k + r
      vector<int> mx(Nmax + 1, 0); vector<string> ex(Nmax + 1);
      for (int k = 0; k <= KM; k++) {
        vector<int> exc(L[k].keys.size());
        pfor((long)L[k].keys.size(), 256, [&](long i, int) { vector<int> D(NO); Dvec(k, i, D); vector<int> mg(P); int best = INT_MAX;
          for (int m = 0; m < P; m++) { bool zp = false, zn = false; for (int s2 = 0; s2 < NO; s2++) if (D[s2] == 0) { if (sig[s2][m] > 0) zp = true; else zn = true; }
            int v; if (zp && zn) v = 0; else { v = INT_MAX; for (int s2 = 0; s2 < NO; s2++) if ((sig[s2][m] > 0) != zp) v = min(v, D[s2]); }
            mg[m] = v; best = min(best, v); }
          int e = INT_MAX; for (int m = 0; m < P; m++) if (opt[k][i] >> m & 1) e = min(e, mg[m] - best);
          // a state whose window holds only the leader (all margins >= r) has all games equal: excess 0
          if (best >= r) e = 0; exc[i] = e; });
        for (size_t i = 0; i < L[k].keys.size(); i++) if (exc[i] > mx[k + r]) { mx[k + r] = exc[i]; int d[16]; unpack(L[k].keys[i], d); char buf[64]; ex[k + r] = "";
            for (int m = 0; m < P; m++) { snprintf(buf, sizeof buf, " %d", d[m]); ex[k + r] += buf; } snprintf(buf, sizeof buf, " opt %d", (int)opt[k][i]); ex[k + r] += buf; } }
      for (int n = 0; n <= Nmax; n++) if (mx[n] > 0) fprintf(fo, "EXCESS r %d N_min %d max_excess %d d%s\n", r, n, mx[n], ex[n].c_str());
    }
    { int shown = 0; for (int k = 0; k <= KM && shown < 3; k++) for (size_t i = 0; i < L[k].keys.size() && shown < 3; i++) if (!(opt[k][i] & mmk[k][i])) {
        int d[16]; unpack(L[k].keys[i], d); fprintf(fo, "  mmfail r %d k %d N_min %d d", r, k, k + r); for (int m = 0; m < P; m++) fprintf(fo, " %d", d[m]);
        fprintf(fo, " opt %d mm %d\n", (int)opt[k][i], (int)mmk[k][i]); shown++; } }
    if (r <= Rmax && !onpath) analyze(r, KM, opt, [](int, long) { return true; });
    optAll[r] = opt;
    fprintf(stderr, "r=%d done (%.1fs)\n", r, now() - t0);
    cur.swap(nxt); curM.swap(nxtM);
  }
  if (onpath) {
    // states reachable from the root of N = Nmax through optimal moves
    vector<vector<vector<char>>> reach(Nmax + 1);
    for (int r = 2; r <= Nmax; r++) { reach[r].resize(Nmax - r + 1); for (int k = 0; k <= Nmax - r; k++) reach[r][k].assign(L[k].keys.size(), 0); }
    reach[Nmax][0][0] = 1;
    for (int r = Nmax; r >= 3; r--) for (int k = 0; k <= Nmax - r; k++) for (size_t i = 0; i < L[k].keys.size(); i++) if (reach[r][k][i]) {
      int dd[16]; unpack(L[k].keys[i], dd);
      for (int m = 0; m < P; m++) if (optAll[r][k][i] >> m & 1) for (int o = 0; o < 2; o++) { int s = o ? -1 : 1; int kk = k + ((dd[m] * s >= 0) ? 1 : -1);
        reach[r - 1][kk][ch[k][i * 2 * P + 2 * m + o]] = 1; } }
    for (int r = 2; r <= min(Rmax, Nmax); r++) { long cnt = 0; for (auto& v : reach[r]) for (char c : v) cnt += c;
      int depth = 0; for (int k = 0; k <= Nmax - r; k++) for (size_t i = 0; i < L[k].keys.size(); i++) if (reach[r][k][i]) { vector<int> D(NO); Dvec(k, i, D);
          for (int s2 = 0; s2 < NO; s2++) if (D[s2] <= r - 1) depth = max(depth, D[s2]); }
      fprintf(fo, "ONPATH N %d r %d reachable_states %ld max_window_depth %d\n", Nmax, r, cnt, depth);
      analyze(r, Nmax - r, optAll[r], [&](int k, long i) { return reach[r][k][i] != 0; }); }
  }
  fclose(fo);
  return 0;
}
