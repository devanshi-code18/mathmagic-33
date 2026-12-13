// rsolve.cpp: exact DP for Math Magic #33, ranking objective (R).
//
// State: d (antisymmetric, d_ij = #i beat j - #j beat i), r = games left.
// V(d,0) = 2^{max_s A_s(d)}, A_s(d) = sum over pairs ordered by s of max(d_uv,0)
// V(d,r) = max_{i<j} f+ V(d+e_ij,r-1) + f- V(d-e_ij,r-1),
//   f = 1 if the result increases |d_ij|, 2 if it decreases it.
// P*(K,N) = V(0,N) / (K! 3^N).
// Symmetry: S_K relabelling, plus d -> -d (reverse every result, reverse guess).
//
// Layers L_k = canonical d with D = sum|d_ij| = k, k <= Nmax-2, stored as exact
// 64-bit ranks of the canonical entry vector within the D-shell.
// Tables val[r][k] for r >= 2, k <= Nmax - r. r = 1 evaluated directly.
#include <bits/stdc++.h>
#include <parallel/algorithm>
#include <omp.h>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef int64_t i64;

static string u128str(u128 x) {
  if (!x) return "0";
  string s;
  while (x) { s.push_back('0' + (int)(x % 10)); x /= 10; }
  reverse(s.begin(), s.end());
  return s;
}
static u128 gcd128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }
static string decstr(u128 num, u128 den, int digits) {
  u128 ip = num / den, rem = num % den;
  string s = u128str(ip) + ".";
  for (int i = 0; i < digits; i++) {  // rem*10 = digit*den + rem', computed without overflow
    u128 nr = 0; int dg = 0;
    for (int t = 0; t < 10; t++) { if (nr >= den - rem) { nr -= den - rem; dg++; } else nr += rem; }
    s.push_back('0' + dg); rem = nr;
  }
  return s;
}
static inline u64 mix64(u64 x) {
  x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33; return x;
}
static inline u64 hash128(u128 k) { return mix64((u64)k ^ mix64((u64)(k >> 64) + 0x9E3779B97F4A7C15ULL)); }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static long rss_mb() {
  FILE* f = fopen("/proc/self/status", "r"); if (!f) return -1; char line[256]; long v = -1;
  while (fgets(line, sizeof line, f)) if (!strncmp(line, "VmRSS:", 6)) { v = atol(line + 6) / 1024; break; }
  fclose(f); return v;
}

template <class T> static inline void isort(T* a, int n) {
  for (int i = 1; i < n; i++) { T x = a[i]; int j = i - 1; while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; j--; } a[j + 1] = x; }
}

// A layer: ranks (u64, exact bijective code of the canonical d within its
// D = sum|d| shell) sorted by (hash, rank), with a bucket directory on the top
// hash bits (about 32 keys per bucket); lookup = binary search in one bucket.
static inline u64 hk(u64 k) { return mix64(k + 0x9E3779B97F4A7C15ULL); }
static inline bool lessH(u64 a, u64 b) {
  u64 ha = hk(a), hb = hk(b);
  return ha < hb || (ha == hb && a < b);
}
struct Layer {
  vector<u64> keys;
  vector<uint32_t> dir;
  int bits = 0;
  inline size_t bucket(u64 h) const { return bits ? (size_t)(h >> (64 - bits)) : 0; }
  long find(u64 k) const {
    u64 h = hk(k);
    size_t b = bucket(h), lo = dir[b], hi = dir[b + 1];
    while (lo < hi) {
      size_t mid = (lo + hi) >> 1;
      u64 km = keys[mid]; u64 hm = hk(km);
      if (hm < h || (hm == h && km < k)) lo = mid + 1; else hi = mid;
    }
    if (lo < keys.size() && keys[lo] == k) return (long)lo;
    return -1;
  }
  void sort_keys() {
    __gnu_parallel::sort(keys.begin(), keys.end(), lessH, __gnu_parallel::balanced_quicksort_tag());
  }
  void build_index() {
    size_t n = keys.size();
    bits = 0; while (bits < 40 && ((size_t)32 << (bits + 1)) <= n) bits++;
    size_t nb = (size_t)1 << bits;
    dir.assign(nb + 1, 0);
    if (n >= 0xFFFFFFFFull) { fprintf(stderr, "layer too large for u32 directory\n"); exit(5); }
#pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n; i++) {
      size_t bi = bucket(hk(keys[i]));
      size_t bp = i ? bucket(hk(keys[i - 1])) + 1 : 0;
      for (size_t q = bp; q <= bi; q++) dir[q] = (uint32_t)i;
    }
    size_t last = n ? bucket(hk(keys[n - 1])) + 1 : 0;
    for (size_t q = last; q <= nb; q++) dir[q] = (uint32_t)n;
  }
  void release() { vector<u64>().swap(keys); vector<uint32_t>().swap(dir); }
};

template <int K, class VT> struct Solver {
  static constexpr int P = K * (K - 1) / 2;
  static constexpr int B = (128 / P > 32) ? 32 : 128 / P;
  static constexpr i64 OFF = (i64)1 << (B - 1);
  static constexpr int NS = 1 << K;
  int pr_i[P], pr_j[P], pidx[K][K];
  bool useNeg;
  int Nmax;
  vector<Layer> L;
  vector<vector<vector<VT>>> val;  // val[r][k][idx]

  Solver(int nmax, bool neg) : useNeg(neg), Nmax(nmax) {
    int p = 0;
    for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) { pr_i[p] = i; pr_j[p] = j; pidx[i][j] = p; pidx[j][i] = p; p++; }
    if (Nmax >= OFF) { fprintf(stderr, "Nmax too large for key packing\n"); exit(1); }
    init_rank();
  }

  // ---- exact ranking of entry vectors with fixed L1 norm ----
  // C[m][s] = #integer vectors of length m with sum|x| = s; entries ranked in
  // column-major order, value order -s..s at each position.
  vector<u64> cum; int SM = 0;
  inline const u64* cumrow(int m, int s) const { return &cum[((size_t)m * (SM + 1) + s) * (2 * SM + 2)]; }
  void init_rank() {
    SM = max(Nmax, 1);
    vector<vector<u128>> C(P + 1, vector<u128>(SM + 1, 0));
    C[0][0] = 1;
    for (int m = 1; m <= P; m++) for (int s2 = 0; s2 <= SM; s2++) {
      u128 v = C[m - 1][s2];
      for (int t = 1; t <= s2; t++) v += 2 * C[m - 1][s2 - t];
      C[m][s2] = v;
    }
    for (int s2 = 0; s2 <= SM; s2++) if (C[P][s2] >> 64) { fprintf(stderr, "rank space exceeds 64 bits at D=%d\n", s2); exit(1); }
    cum.assign((size_t)P * (SM + 1) * (2 * SM + 2), 0);
    for (int m = 0; m < P; m++) for (int s2 = 0; s2 <= SM; s2++) {
      u64* row = &cum[((size_t)m * (SM + 1) + s2) * (2 * SM + 2)];
      row[0] = 0;
      for (int j = 0; j <= 2 * s2; j++) row[j + 1] = row[j] + (u64)C[m][s2 - abs(j - s2)];
    }
  }
  u64 rank_entries(const int* e, int D) const {
    u64 r = 0; int s2 = D;
    for (int t = 0; t < P; t++) { r += cumrow(P - 1 - t, s2)[e[t] + s2]; s2 -= abs(e[t]); }
    return r;
  }
  void unrank_entries(u64 r, int D, int* e) const {
    int s2 = D;
    for (int t = 0; t < P; t++) {
      const u64* row = cumrow(P - 1 - t, s2);
      int j = 0; while (j < 2 * s2 && row[j + 1] <= r) j++;
      r -= row[j]; e[t] = j - s2; s2 -= abs(e[t]);
    }
  }
  void unpack(u128 key, int* e) const {
    for (int t = P - 1; t >= 0; t--) { e[t] = (int)((i64)(u64)(key & (((u128)1 << B) - 1)) - OFF); key >>= B; }
  }
  u128 pack_d(const int8_t* d) const {  // d already in canonical labelling
    u128 key = 0;
    for (int a = 1; a < K; a++) for (int b = 0; b < a; b++) key = (key << B) | (u128)(u64)(d[pidx[b][a]] + OFF);
    return key;
  }
  u64 key_rank(u128 key, int D) const { int e[P > 0 ? P : 1]; unpack(key, e); return rank_entries(e, D); }
  u64 crank(const int8_t* d, int D) const { return key_rank(canon(d), D); }
  void decode_rank(u64 r, int D, int8_t* d) const {
    int e[P > 0 ? P : 1]; unrank_entries(r, D, e);
    for (int a = 1; a < K; a++) for (int b = 0; b < a; b++) d[pidx[b][a]] = (int8_t)e[a * (a - 1) / 2 + b];
  }


  void tomat(const int8_t* d, int m[K][K]) const {
    for (int i = 0; i < K; i++) m[i][i] = 0;
    for (int p = 0; p < P; p++) { m[pr_i[p]][pr_j[p]] = d[p]; m[pr_j[p]][pr_i[p]] = -d[p]; }
  }

  // canonical key of matrix m under S_K: lex-min column-major upper triangle,
  // searched only over orderings that respect an invariant vertex partition.
  u128 canon_sign(const int m[K][K]) const {
    u64 inv[K], nv[K];
    for (int i = 0; i < K; i++) {
      int v[K]; int n = 0;
      for (int j = 0; j < K; j++) if (j != i) v[n++] = m[i][j];
      isort(v, n);
      u64 h = 0x51ED27A3C0FFEEULL;
      for (int t = 0; t < n; t++) h = mix64(h ^ (u64)(v[t] + 4096));
      inv[i] = h;
    }
    auto ndist = [&](const u64* a) { u64 b[K]; memcpy(b, a, sizeof b); isort(b, K); int c = 1; for (int i = 1; i < K; i++) c += b[i] != b[i - 1]; return c; };
    int nc = ndist(inv);
    for (int it = 0; it < K && nc < K; it++) {
      for (int i = 0; i < K; i++) {
        u64 t[K]; int n = 0;
        for (int j = 0; j < K; j++) if (j != i) t[n++] = mix64(inv[j] + (u64)(m[i][j] + 4096) * 0x9E3779B97F4A7C15ULL);
        isort(t, n);
        u64 h = inv[i];
        for (int q = 0; q < n; q++) h = mix64(h ^ t[q]);
        nv[i] = h;
      }
      int nn = ndist(nv);
      memcpy(inv, nv, sizeof inv);
      if (nn <= nc) break;
      nc = nn;
    }
    int ord[K];
    for (int i = 0; i < K; i++) ord[i] = i;
    sort(ord, ord + K, [&](int a, int b) { return inv[a] < inv[b]; });
    int cs[K], ce[K];
    for (int a = 0; a < K;) {
      int b = a; while (b < K && inv[ord[b]] == inv[ord[a]]) b++;
      for (int q = a; q < b; q++) { cs[q] = a; ce[q] = b; }
      a = b;
    }
    int perm[K], cur[P > 0 ? P : 1], best[P > 0 ? P : 1];
    bool used[K] = {};
    bool lessAt[K + 1] = {};
    bool have = false;
    // recursive lex-min search
    struct Ctx { const int (*m)[K]; int* ord; int* cs; int* ce; int* perm; int* cur; int* best; bool* used; bool* lessAt; bool* have; };
    Ctx c{m, ord, cs, ce, perm, cur, best, used, lessAt, &have};
    dfs(c, 0);
    u128 key = 0;
    for (int t = 0; t < P; t++) key = (key << B) | (u128)(u64)(best[t] + OFF);
    return key;
  }
  template <class C> static void dfs(C& c, int a) {
    if (a == K) {
      if (!*c.have || c.lessAt[K]) {
        memcpy(c.best, c.cur, sizeof(int) * P);
        *c.have = true;
        for (int t = 0; t <= K; t++) c.lessAt[t] = false;
      }
      return;
    }
    int base = a * (a - 1) / 2;
    for (int q = c.cs[a]; q < c.ce[a]; q++) {
      int v = c.ord[q];
      if (c.used[v]) continue;
      bool l = c.lessAt[a], skip = false;
      for (int b = 0; b < a; b++) {
        int e = c.m[c.perm[b]][v];
        c.cur[base + b] = e;
        if (*c.have && !l) {
          if (e > c.best[base + b]) { skip = true; break; }
          if (e < c.best[base + b]) l = true;
        }
      }
      if (skip) continue;
      c.used[v] = true; c.perm[a] = v; c.lessAt[a + 1] = l;
      dfs(c, a + 1);
      c.used[v] = false;
    }
  }

  u128 canon(const int8_t* d) const {
    int m[K][K];
    tomat(d, m);
    u128 k1 = canon_sign(m);
    if (!useNeg) return k1;
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) m[i][j] = -m[i][j];
    u128 k2 = canon_sign(m);
    return k1 < k2 ? k1 : k2;
  }
  void decode(u128 key, int8_t* d) const {
    int e[P > 0 ? P : 1];
    for (int t = P - 1; t >= 0; t--) { e[t] = (int)((i64)(u64)(key & (((u128)1 << B) - 1)) - OFF); key >>= B; }
    for (int a = 1; a < K; a++) for (int b = 0; b < a; b++) d[pidx[b][a]] = (int8_t)e[a * (a - 1) / 2 + b];
  }
  static int Dsum(const int8_t* d) { int s = 0; for (int p = 0; p < P; p++) s += abs((int)d[p]); return s; }

  // ---- direct evaluation for r = 0 and r = 1 ----
  struct AgreeTab { int F[NS]; int col[K][NS]; };
  void agree(const int m[K][K], AgreeTab& t) const {
    for (int v = 0; v < K; v++) {
      t.col[v][0] = 0;
      for (int S = 1; S < NS; S++) { int y = __builtin_ctz(S); t.col[v][S] = t.col[v][S & (S - 1)] + max(m[y][v], 0); }
    }
    t.F[0] = 0;
    for (int S = 1; S < NS; S++) {
      int b = INT_MIN;
      for (int x = 0; x < K; x++) if (S >> x & 1) { int w = t.F[S ^ (1 << x)] + t.col[x][S ^ (1 << x)]; if (w > b) b = w; }
      t.F[S] = b;
    }
  }
  int amax(const int8_t* d) const { int m[K][K]; tomat(d, m); AgreeTab t; agree(m, t); return t.F[NS - 1]; }
  // M[i][j] = max agreement over orders with i above j
  void Mmat(const int m[K][K], int M[K][K]) const {
    AgreeTab t; agree(m, t);
    int H[NS];
    for (int T = 0; T < NS; T++) {
      int U = (NS - 1) ^ T, cr = 0;
      for (int z = 0; z < K; z++) if (U >> z & 1) cr += t.col[z][T];
      H[T] = cr + t.F[U];
    }
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) M[i][j] = INT_MIN / 2;
    for (int T = 1; T < NS - 1; T++) {
      for (int i = 0; i < K; i++) if (T >> i & 1) {
        int S = T ^ (1 << i);
        int v = t.F[S] + t.col[i][S] + H[T];
        for (int j = 0; j < K; j++) if (!(T >> j & 1)) if (v > M[i][j]) M[i][j] = v;
      }
    }
  }
  u128 V1(const int8_t* d) const {
    int m[K][K]; tomat(d, m);
    int M[K][K]; Mmat(m, M);
    u128 best = 0;
    for (int p = 0; p < P; p++) {
      int i = pr_i[p], j = pr_j[p], x = d[p];
      int Ap, Am; u128 fp, fm;
      if (x >= 0) { Ap = max(M[i][j] + 1, M[j][i]); fp = 1; } else { Ap = max(M[i][j], M[j][i] - 1); fp = 2; }
      if (x <= 0) { Am = max(M[j][i] + 1, M[i][j]); fm = 1; } else { Am = max(M[j][i], M[i][j] - 1); fm = 2; }
      u128 v = fp * ((u128)1 << Ap) + fm * ((u128)1 << Am);
      if (v > best) best = v;
    }
    return best;
  }
  u128 V0(const int8_t* d) const { return (u128)1 << amax(d); }

  // value lookup for r >= 2 (d any labelling, D(d) <= Nmax - r)
  u128 Vtab(const int8_t* d, int r) const {
    int D = Dsum(d);
    long idx = L[D].find(crank(d, D));
    if (idx < 0) { fprintf(stderr, "lookup miss D=%d r=%d\n", D, r); exit(2); }
    return (u128)val[r][D][idx];
  }
  u128 Vany(const int8_t* d, int r) const {
    if (r == 0) return V0(d);
    if (r == 1) return V1(d);
    return Vtab(d, r);
  }
  // per-pair values at (d, r): child combination for each pair
  void pairvals(const int8_t* dd, int r, u128* out) const {
    int8_t d[P > 0 ? P : 1]; memcpy(d, dd, P);
    for (int p = 0; p < P; p++) {
      int x = d[p];
      u128 fp = x >= 0 ? 1 : 2, fm = x <= 0 ? 1 : 2;
      d[p] = x + 1; u128 a = Vany(d, r - 1);
      d[p] = x - 1; u128 b = Vany(d, r - 1);
      d[p] = x;
      out[p] = fp * a + fm * b;
    }
  }

  // ---- BFS over layers (canonical augmentation: each class generated once) ----
  // child c of canonical parent p is kept iff its designated parent equals p:
  // designated parent of c = canon(canonical c with its first nonzero
  // column-major entry moved one step toward 0).
  u128 designated_parent(u128 kc) const {
    int8_t d[P > 0 ? P : 1];
    decode(kc, d);
    for (int a = 1; a < K; a++) for (int b = 0; b < a; b++) {
      int p = pidx[b][a];
      if (d[p] != 0) { d[p] += d[p] > 0 ? -1 : 1; return canon(d); }
    }
    return 0;
  }
  void build_layers(int kmax, int nthreads) {
    L.assign(kmax + 1, Layer());
    int8_t z[P > 0 ? P : 1] = {};
    L[0].keys.push_back(crank(z, 0));
    L[0].build_index();
    const size_t BLK = 1 << 18;
    for (int n = 1; n <= kmax; n++) {
      double t0 = now();
      size_t prev = L[n - 1].keys.size();
      vector<vector<vector<u64>>> out(nthreads);
#pragma omp parallel num_threads(nthreads)
      {
        int tid = omp_get_thread_num();
        auto& mine = out[tid];
#pragma omp for schedule(dynamic, 64)
        for (size_t idx = 0; idx < prev; idx++) {
          int8_t d[P > 0 ? P : 1];
          decode_rank(L[n - 1].keys[idx], n - 1, d);
          u128 kp = pack_d(d);
          u128 loc[2 * P > 0 ? 2 * P : 1]; int nl = 0;
          for (int p = 0; p < P; p++) {
            int x = d[p];
            for (int s = -1; s <= 1; s += 2) {
              if ((s > 0 && x < 0) || (s < 0 && x > 0)) continue;
              d[p] = x + s;
              u128 k = canon(d);
              d[p] = x;
              bool dup = false;
              for (int q = 0; q < nl; q++) if (loc[q] == k) { dup = true; break; }
              if (dup) continue;
              loc[nl++] = k;
              if (designated_parent(k) != kp) continue;
              if (mine.empty() || mine.back().size() == BLK) { mine.emplace_back(); mine.back().reserve(BLK); }
              mine.back().push_back(key_rank(k, n));
            }
          }
        }
      }
      size_t tot = 0;
      for (auto& v : out) for (auto& b : v) tot += b.size();
      Layer& Ln = L[n];
      Ln.keys.resize(tot);
      size_t o = 0;
      for (auto& v : out) { for (auto& b : v) { memcpy(&Ln.keys[o], b.data(), b.size() * sizeof(u64)); o += b.size(); vector<u64>().swap(b); } }
      vector<vector<vector<u64>>>().swap(out);
      Ln.sort_keys();
      for (size_t i = 1; i < tot; i++) if (Ln.keys[i] == Ln.keys[i - 1]) { fprintf(stderr, "duplicate key in layer %d\n", n); exit(4); }
      Ln.build_index();
      fprintf(stderr, "  L[%d] = %zu  (%.2fs, rss %ld MB)\n", n, Ln.keys.size(), now() - t0, rss_mb());
    }
  }

  int keepD = 2;  // layers/values with D <= keepD (as a function of r) are kept for strategy output
  void solve_values(int nthreads, int stratmax) {
    val.assign(Nmax + 1, {});
    for (int r = 2; r <= Nmax; r++) {
      double t0 = now();
      int kmax = Nmax - r;
      val[r].assign(kmax + 1, {});
      size_t tot = 0;
      for (int k = 0; k <= kmax; k++) {
        size_t n = L[k].keys.size();
        val[r][k].assign(n, 0);
        tot += n;
#pragma omp parallel for schedule(dynamic, 64) num_threads(nthreads)
        for (size_t idx = 0; idx < n; idx++) {
          int8_t d[P > 0 ? P : 1];
          decode_rank(L[k].keys[idx], k, d);
          u128 best = 0;
          for (int p = 0; p < P; p++) {
            int x = d[p];
            u128 fp = x >= 0 ? 1 : 2, fm = x <= 0 ? 1 : 2;
            u128 a, b;
            d[p] = x + 1; a = (r == 2) ? V1(d) : Vtab(d, r - 1);
            d[p] = x - 1; b = (r == 2) ? V1(d) : Vtab(d, r - 1);
            d[p] = x;
            u128 v = fp * a + fm * b;
            if (v > best) best = v;
          }
          if (best > (u128)numeric_limits<VT>::max()) { fprintf(stderr, "value overflow\n"); exit(3); }
          val[r][k][idx] = (VT)best;
        }
      }
      // free what later stages and strategy output no longer need
      if (r >= 3) {
        int rp = r - 1, keep = max(2, stratmax - rp);
        for (int k = keep + 1; k < (int)val[rp].size(); k++) vector<VT>().swap(val[rp][k]);
      }
      for (int k = max(Nmax - r + 1, max(stratmax, 2) + 1); k < (int)L.size(); k++) L[k].release();
      fprintf(stderr, "  r=%d: %zu states (%.2fs, rss %ld MB)\n", r, tot, now() - t0, rss_mb());
    }
  }

  u128 root(int N) const {
    int8_t z[P > 0 ? P : 1] = {};
    return Vany(z, N);
  }

  // ---- strategy extraction ----
  string pname(int p) const { string s; s += char('A' + pr_i[p]); s += char('A' + pr_j[p]); return s; }
  vector<int> optset(const int8_t* d, int r) const {
    vector<u128> pv(P); pairvals(d, r, pv.data());
    u128 mx = *max_element(pv.begin(), pv.end());
    vector<int> o; for (int p = 0; p < P; p++) if (pv[p] == mx) o.push_back(p);
    return o;
  }
  vector<int> guess(const int8_t* d) const {
    int m[K][K]; tomat(d, m); AgreeTab t; agree(m, t);
    vector<int> bottomup; int S = NS - 1;
    while (S) {  // peel bottom element, lowest index first among optimal
      for (int x = 0; x < K; x++) if (S >> x & 1) {
        if (t.F[S ^ (1 << x)] + t.col[x][S ^ (1 << x)] == t.F[S]) { bottomup.push_back(x); S ^= 1 << x; break; }
      }
    }
    reverse(bottomup.begin(), bottomup.end());
    return bottomup;  // best first
  }
  // writes policy file; returns (#move lines, #guess lines)
  pair<size_t, size_t> write_strategy(int N, const string& path, u128 weight) const {
    FILE* f = fopen(path.c_str(), "w");
    u128 den = 1; for (int i = 2; i <= K; i++) den *= i; for (int i = 0; i < N; i++) den *= 3;
    u128 g = gcd128(weight, den);
    fprintf(f, "# mm33 ranking strategy v1. Players 0..K-1. d entries in PAIRS order, d_ij = #(i beat j) - #(j beat i).\n");
    fprintf(f, "# M r d.. -> i j [opt p1 p2 ..]: at state d with r games left play i vs j (opt = all optimal pair indices).\n");
    fprintf(f, "# G d.. -> order: final guess, best first. P(correct) = WEIGHT / (K! 3^N).\n");
    fprintf(f, "K %d\nN %d\nWEIGHT %s\nVALUE %s/%s\nPAIRS", K, N, u128str(weight).c_str(), u128str(weight / g).c_str(), u128str(den / g).c_str());
    for (int p = 0; p < P; p++) fprintf(f, " %d%d", pr_i[p], pr_j[p]);
    fprintf(f, "\n");
    set<pair<int, vector<int8_t>>> seen;
    set<vector<int8_t>> seenG;
    size_t nm = 0, ng = 0;
    vector<pair<int, vector<int8_t>>> stack;
    stack.push_back({N, vector<int8_t>(P, 0)});
    while (!stack.empty()) {
      auto [r, dv] = stack.back(); stack.pop_back();
      if (r == 0) {
        if (!seenG.insert(dv).second) continue;
        auto o = guess(dv.data());
        fprintf(f, "G");
        for (int p = 0; p < P; p++) fprintf(f, " %d", (int)dv[p]);
        fprintf(f, " ->");
        for (int x : o) fprintf(f, " %d", x);
        fprintf(f, "\n"); ng++;
        continue;
      }
      if (!seen.insert({r, dv}).second) continue;
      if (nm > 4000000) { fclose(f); remove(path.c_str()); return {0, 0}; }
      auto o = optset(dv.data(), r);
      int p = o[0];
      fprintf(f, "M %d", r);
      for (int q = 0; q < P; q++) fprintf(f, " %d", (int)dv[q]);
      fprintf(f, " -> %d %d opt", pr_i[p], pr_j[p]);
      for (int q : o) fprintf(f, " %d", q);
      fprintf(f, "\n"); nm++;
      auto c = dv; c[p] = dv[p] + 1; stack.push_back({r - 1, c});
      c[p] = dv[p] - 1; stack.push_back({r - 1, c});
    }
    fclose(f);
    return {nm, ng};
  }
};

template <int K, class VT> int run2(int Nmax, bool neg, int nthreads, const string& outdir, int stratmax) {
  double t0 = now();
  Solver<K, VT> S(Nmax, neg);
  fprintf(stderr, "value bytes=%d\n", (int)sizeof(VT));
  fprintf(stderr, "K=%d Nmax=%d neg=%d threads=%d bits/entry=%d\n", K, Nmax, (int)neg, nthreads, S.B);
  int kmax = max(0, Nmax - 2);
  S.build_layers(kmax, nthreads);
  size_t tot = 0; for (auto& l : S.L) tot += l.keys.size();
  fprintf(stderr, "layers done: %zu canonical states with D<=%d (%.1fs)\n", tot, kmax, now() - t0);
  S.solve_values(nthreads, stratmax);
  fprintf(stderr, "values done (%.1fs, rss %ld MB)\n", now() - t0, rss_mb());
  string rp = outdir + "/R_K" + to_string(K) + (neg ? "" : "_noneg") + ".tsv";
  FILE* f = fopen(rp.c_str(), "w");
  fprintf(f, "K\tN\tweight\tprob\tdecimal\topt_after_AbeatsB\n");
  for (int N = 0; N <= Nmax; N++) {
    u128 w = S.root(N);
    u128 den = 1; for (int i = 2; i <= K; i++) den *= i; for (int i = 0; i < N; i++) den *= 3;
    u128 g = gcd128(w, den);
    string opt1 = "-";
    if (N >= 2 && K >= 2) {
      int8_t d[Solver<K, VT>::P > 0 ? Solver<K, VT>::P : 1] = {}; d[0] = 1;
      auto o = S.optset(d, N - 1); opt1.clear();
      for (size_t q = 0; q < o.size(); q++) { if (q) opt1 += ","; opt1 += S.pname(o[q]); }
    }
    fprintf(f, "%d\t%d\t%s\t%s/%s\t%s\t%s\n", K, N, u128str(w).c_str(), u128str(w / g).c_str(), u128str(den / g).c_str(), decstr(w, den, 15).c_str(), opt1.c_str());
    printf("K=%d N=%d  %s/%s = %s  opt2=%s\n", K, N, u128str(w / g).c_str(), u128str(den / g).c_str(), decstr(w, den, 12).c_str(), opt1.c_str());
    fflush(stdout);
    if (N >= 1 && N <= stratmax) {
      string sp = outdir + "/strat/R_K" + to_string(K) + "_N" + to_string(N) + ".txt";
      auto [nm, ng] = S.write_strategy(N, sp, w);
      fprintf(stderr, "  strategy N=%d: %zu move states, %zu leaves\n", N, nm, ng);
    }
  }
  fclose(f);
  fprintf(stderr, "total %.1fs, peak rss %ld MB\n", now() - t0, rss_mb());
  return 0;
}

template <int K> int run(int Nmax, bool neg, int nthreads, const string& outdir, int stratmax) {
  // bound: V(d,r) <= K! 3^Nmax (probability <= 1)
  long double b = 1; for (int i = 2; i <= K; i++) b *= i; for (int i = 0; i < Nmax; i++) b *= 3;
  if (b < 1.8e19L) return run2<K, u64>(Nmax, neg, nthreads, outdir, stratmax);
  if (b < 3.0e38L) return run2<K, u128>(Nmax, neg, nthreads, outdir, stratmax);
  fprintf(stderr, "K! 3^N exceeds 128 bits\n"); return 1;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: rsolve K Nmax [threads] [outdir] [strat_maxN] [noneg]\n"); return 1; }
  int K = atoi(argv[1]), N = atoi(argv[2]);
  int th = argc > 3 ? atoi(argv[3]) : 16;
  string out = argc > 4 ? argv[4] : "results";
  int sm = argc > 5 ? atoi(argv[5]) : 0;
  bool neg = !(argc > 6 && string(argv[6]) == "noneg");
  omp_set_num_threads(th);
  system(("mkdir -p " + out + "/strat").c_str());
  switch (K) {
    case 2: return run<2>(N, neg, th, out, sm);
    case 3: return run<3>(N, neg, th, out, sm);
    case 4: return run<4>(N, neg, th, out, sm);
    case 5: return run<5>(N, neg, th, out, sm);
    case 6: return run<6>(N, neg, th, out, sm);
    case 7: return run<7>(N, neg, th, out, sm);
    case 8: return run<8>(N, neg, th, out, sm);
  }
  return 1;
}
