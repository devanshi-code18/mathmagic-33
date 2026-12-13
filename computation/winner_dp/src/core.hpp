// core.hpp -- shared pieces of the W solvers (see wsolve.cpp header for the recursion)
#pragma once
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <string>
#include <thread>
#include <vector>
#include <immintrin.h>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 smix(u64 x) {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

struct Key {
  u64 a, b;
  bool operator==(const Key& o) const { return a == o.a && b == o.b; }
  bool operator<(const Key& o) const { return a < o.a || (a == o.a && b < o.b); }
};
static inline u64 khash(const Key& k) { return smix(k.a ^ smix(k.b)); }

static string u128str(u128 v) {
  if (!v) return "0";
  string s;
  while (v) { s += char('0' + (int)(v % 10)); v /= 10; }
  reverse(s.begin(), s.end());
  return s;
}
static u128 gcd128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }

static double now_s() {
  return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}

static int g_threads = 1;
template <class Fn>
static void parallel_for(size_t n, size_t chunk, Fn f) {
  atomic<size_t> next{0};
  auto work = [&]() {
    for (;;) {
      size_t s = next.fetch_add(chunk);
      if (s >= n) break;
      size_t e = min(n, s + chunk);
      for (size_t i = s; i < e; i++) f(i);
    }
  };
  if (g_threads <= 1 || n <= chunk) { work(); return; }
  vector<thread> th;
  for (int t = 0; t < g_threads; t++) th.emplace_back(work);
  for (auto& x : th) x.join();
}

// Prefix-free code: 0 -> "0"; v != 0 -> "1", sign, (|v|-1) ones, "0".  Length P + nnz + M.
template <int P>
static inline void encode(const int8_t* d, Key& k) {
  u128 v = 0;
  int pos = 0;
  for (int p = 0; p < P; p++) {
    int x = d[p];
    if (x == 0) { pos++; continue; }
    int a = x > 0 ? x : -x;
    v |= (u128)1 << pos; pos++;
    if (x < 0) v |= (u128)1 << pos;
    pos++;
    if (a > 1) v |= ((((u128)1) << (a - 1)) - 1) << pos;
    pos += a;
  }
  k.a = (u64)v; k.b = (u64)(v >> 64);
}
template <int P>
static inline void decode(const Key& k, int8_t* d) {
  u128 v = ((u128)k.b << 64) | k.a;
  for (int p = 0; p < P; p++) {
    if (!(v & 1)) { d[p] = 0; v >>= 1; continue; }
    v >>= 1;
    int neg = (int)(v & 1);
    v >>= 1;
    int a = 1;
    while (v & 1) { a++; v >>= 1; }
    v >>= 1;
    d[p] = (int8_t)(neg ? -a : a);
  }
}

// pair index for i<j: column-major, idx = j(j-1)/2 + i
static inline int pidx(int i, int j) { return j * (j - 1) / 2 + i; }

template <int K>
struct Canon {
  static constexpr int P = K * (K - 1) / 2;
  int m[K][K];
  uint8_t best[P];
  int bestOrd[K];
  bool have;
  void setFrom(const int8_t* d) {
    for (int i = 0; i < K; i++) m[i][i] = 0;
    for (int j = 1; j < K; j++)
      for (int i = 0; i < j; i++) { int v = d[pidx(i, j)]; m[i][j] = v; m[j][i] = -v; }
  }
  static int ndistinct(const u64* c) {
    u64 t[K];
    memcpy(t, c, sizeof t);
    sort(t, t + K);
    int n = 1;
    for (int i = 1; i < K; i++) n += (t[i] != t[i - 1]);
    return n;
  }
  void refine(u64* c) {
    int n0 = ndistinct(c);
    for (int it = 0; it <= K; it++) {
      if (n0 == K) return;
      u64 nc[K];
      for (int v = 0; v < K; v++) {
        u64 s = 0;
        for (int u = 0; u < K; u++)
          if (u != v) s += smix(c[u] + (u64)(m[v][u] + 128) * 0x9E3779B97F4A7C15ULL);
        nc[v] = smix(c[v] * 0xff51afd7ed558ccdULL + s);
      }
      int n1 = ndistinct(nc);
      memcpy(c, nc, sizeof nc);
      if (n1 == n0) return;
      n0 = n1;
    }
  }
  bool twins(int v, int w) const {
    if (m[v][w]) return false;
    for (int u = 0; u < K; u++)
      if (u != v && u != w && m[v][u] != m[w][u]) return false;
    return true;
  }
  void leaf(const int* ord) {
    uint8_t enc[P];
    for (int b = 1; b < K; b++)
      for (int a = 0; a < b; a++) enc[pidx(a, b)] = (uint8_t)(int8_t)m[ord[a]][ord[b]];
    if (!have || memcmp(enc, best, P) < 0) {
      memcpy(best, enc, P);
      memcpy(bestOrd, ord, sizeof bestOrd);
      have = true;
    }
  }
  void search(u64* c) {
    refine(c);
    int ord[K];
    for (int i = 0; i < K; i++) ord[i] = i;
    sort(ord, ord + K, [&](int a, int b) { return c[a] < c[b]; });
    int cs = -1, ce = -1;
    for (int i = 0; i < K;) {
      int j = i;
      while (j + 1 < K && c[ord[j + 1]] == c[ord[i]]) j++;
      if (j > i) { cs = i; ce = j; break; }
      i = j + 1;
    }
    if (cs < 0) { leaf(ord); return; }
    int reps[K], nr = 0;
    for (int t = cs; t <= ce; t++) {
      int v = ord[t];
      bool dup = false;
      for (int q = 0; q < nr; q++)
        if (twins(v, reps[q])) { dup = true; break; }
      if (!dup) reps[nr++] = v;
    }
    for (int q = 0; q < nr; q++) {
      u64 c2[K];
      memcpy(c2, c, sizeof c2);
      c2[reps[q]] = smix(c2[reps[q]] ^ 0x1234567890abcdefULL);
      search(c2);
    }
  }
  // canonical form of d in best[] (as int8), bestOrd[pos] = original vertex at canonical position pos
  void run(const int8_t* d) {
    setFrom(d);
    have = false;
    u64 c[K];
    for (int i = 0; i < K; i++) c[i] = 0;
    search(c);
  }
  void key(Key& k) const { encode<P>((const int8_t*)best, k); }
};

// L(d) = max_x Z_x(d), Z_x = sum_{top(s)=x} prod_{u above v} 2^{max(d_uv,0)}
template <int K, class V>
static V leafZ(const int8_t* d, V* Z /* may be null */) {
  constexpr int FULL = (1 << K) - 1;
  uint8_t E[K][1 << K];
  int dp[K][K];
  for (int i = 0; i < K; i++) dp[i][i] = 0;
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int v = d[pidx(i, j)];
      dp[i][j] = v > 0 ? v : 0;
      dp[j][i] = v < 0 ? -v : 0;
    }
  for (int u = 0; u < K; u++) {
    E[u][0] = 0;
    for (int S = 1; S <= FULL; S++) {
      int lb = __builtin_ctz(S);
      E[u][S] = E[u][S & (S - 1)] + dp[u][lb];
    }
  }
  V g[1 << K];
  g[0] = 1;
  for (int S = 1; S < FULL; S++) {
    V s = 0;
    for (int T = S; T; T &= T - 1) {
      int u = __builtin_ctz(T);
      int R = S ^ (1 << u);
      s += g[R] << E[u][R];
    }
    g[S] = s;
  }
  V best = 0;
  for (int x = 0; x < K; x++) {
    int R = FULL ^ (1 << x);
    V z = g[R] << E[x][R];
    if (Z) Z[x] = z;
    if (z > best) best = z;
  }
  return best;
}

// F(d,1) directly.  For each top candidate x, orders of U = V\{x}: prefix sums g(S), suffix sums h(S),
// t(S,i) = weight of orders with exactly S above i, Q_x(i>j) = sum_{S not containing i,j} t(S,i).
// Changing d_ij only rescales the i-above-j and j-above-i parts (exact power-of-two shifts).
template <int K, class V>
static void margins(const int8_t* d, int* A, V* Zr, V (&Q)[K][K][K]) {
  constexpr int FULL = (1 << K) - 1;
  int e[K][K];
  for (int i = 0; i < K; i++) e[i][i] = 0;
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int v = d[pidx(i, j)];
      e[i][j] = v > 0 ? v : 0;
      e[j][i] = v < 0 ? -v : 0;
    }
  uint8_t E[K][1 << K];
  for (int u = 0; u < K; u++) {
    E[u][0] = 0;
    for (int S = 1; S <= FULL; S++) E[u][S] = E[u][S & (S - 1)] + e[u][__builtin_ctz(S)];
  }
  V g[1 << K], h[1 << K];
  for (int x = 0; x < K; x++) {
    const int U = FULL ^ (1 << x);
    A[x] = E[x][U];
    g[0] = 1;
    for (int S = (0 - U) & U; S; S = (S - U) & U) {
      V s = 0;
      const int R = U & ~S;
      for (int T = S; T; T &= T - 1) {
        int u = __builtin_ctz(T);
        s += g[S ^ (1 << u)] << E[u][R];
      }
      g[S] = s;
    }
    h[U] = 1;
    for (int S = (U - 1) & U;; S = (S - 1) & U) {
      V s = 0;
      const int R = U & ~S;
      for (int T = R; T; T &= T - 1) {
        int u = __builtin_ctz(T);
        s += h[S | (1 << u)] << E[u][R ^ (1 << u)];
      }
      h[S] = s;
      if (S == 0) break;
    }
    Zr[x] = g[U];
#if defined(__AVX512F__) && defined(F1_AVX)
    if constexpr (K <= 8 && sizeof(V) == 8) {
      __m512i Qv[K];
      for (int i = 0; i < K; i++) Qv[i] = _mm512_setzero_si512();
      for (int S = 0;; S = (S - U) & U) {
        const int R = U & ~S;
        for (int T = R; T; T &= T - 1) {
          int i = __builtin_ctz(T);
          u64 t = (u64)((g[S] << E[i][R ^ (1 << i)]) * h[S | (1 << i)]);
          Qv[i] = _mm512_mask_add_epi64(Qv[i], (__mmask8)(R ^ (1 << i)), Qv[i], _mm512_set1_epi64((long long)t));
        }
        if (S == U) break;
      }
      for (int i = 0; i < K; i++) {
        alignas(64) u64 tmp[8];
        _mm512_store_si512((void*)tmp, Qv[i]);
        for (int j = 0; j < K; j++) Q[x][i][j] = (V)tmp[j];
      }
    } else
#endif
    {
      for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++) Q[x][i][j] = 0;
      for (int S = 0;; S = (S - U) & U) {
        const int R = U & ~S;
        for (int T = R; T; T &= T - 1) {
          int i = __builtin_ctz(T);
          V t = (g[S] << E[i][R ^ (1 << i)]) * h[S | (1 << i)];
          for (int W = R ^ (1 << i); W; W &= W - 1) Q[x][i][__builtin_ctz(W)] += t;
        }
        if (S == U) break;
      }
    }
  }
}

template <int K, class V>
static V F1fast(const int8_t* d) {
  int A[K];
  V Zr[K];
  static thread_local V Q[K][K][K];
  margins<K, V>(d, A, Zr, Q);
  V best = 0;
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      const int t = d[pidx(i, j)];
      const int ei = t > 0 ? t : 0, ej = t < 0 ? -t : 0;
      V s = 0;
      for (int sg = -1; sg <= 1; sg += 2) {
        const int t2 = t + sg;
        const int ei2 = t2 > 0 ? t2 : 0, ej2 = t2 < 0 ? -t2 : 0;
        V L = 0;
        for (int x = 0; x < K; x++) {
          V z;
          if (x == i) z = Zr[i] << (A[i] - ei + ei2);
          else if (x == j) z = Zr[j] << (A[j] - ej + ej2);
          else z = (((Q[x][i][j] >> ei) << ei2) + ((Q[x][j][i] >> ej) << ej2)) << A[x];
          if (z > L) L = z;
        }
        s += (abs(t2) > abs(t)) ? L : (V)(2 * L);
      }
      if (s > best) best = s;
    }
  return best;
}

// Last-game lemma (PROVED, see README): with one game left, playing the two players with the largest
// Z_x (leader vs runner-up) is optimal, so F(d,1) = Phi(Z(d)), Phi(v) = 2 v_(1) + max(v_(1), 2 v_(2)),
// v_(1) >= v_(2) the two largest entries.  Phi is positively homogeneous.
template <int K, class V>
static inline V Phi(const V* v) {
  V m1 = 0, m2 = 0;
  for (int x = 0; x < K; x++) {
    if (v[x] > m1) { m2 = m1; m1 = v[x]; }
    else if (v[x] > m2) m2 = v[x];
  }
  V t = 2 * m2;
  return 2 * m1 + (m1 > t ? m1 : t);
}
template <int K, class V>
static V F1closed(const int8_t* d) {
  V Z[K];
  leafZ<K, V>(d, Z);
  return Phi<K, V>(Z);
}
// F(d,2) from the pairwise marginals of d alone: playing p=(i,j) then the last game gives
// c+ F(d+e_p,1) + c- F(d-e_p,1) = Phi(Z + A^p) + Phi(Z + B^p), A^p_x = weight of top-x orders with i above j,
// B^p = Z - A^p (c+ Z_x(d+e_p) = 2A_x + B_x, c- Z_x(d-e_p) = A_x + 2B_x).
#if defined(__AVX512F__) && defined(__AVX512DQ__) && defined(F1_AVX)
#define HAVE_STATS8 1
// Same statistics as statsOf, K <= 8, u64. One prefix DP G and one suffix DP H over V serve every top player x:
// top-x prefix sums g_x(S) = G(S) >> sum_{u in S} e[u][x] (exact), top-x suffix sums h_x(T) = H(T u {x}).
// A^{(i,j)}_x = 2^{A_x} sum_{S <= V\{x,i,j}} g_x(S) 2^{E_i(V\S\{i,x})} h_x(S u {i}), accumulated in 8 lanes (x).
template <int K>
static void statsOf8(const int8_t* d, u64* Z, u64 (*AP)[K]) {
  constexpr int FULL = (1 << K) - 1, NS = 1 << K, P = K * (K - 1) / 2;
  int e[8][8] = {};
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int v = d[pidx(i, j)];
      e[i][j] = v > 0 ? v : 0;
      e[j][i] = v < 0 ? -v : 0;
    }
  alignas(64) uint8_t Er[NS][8], Ec[NS][8];  // Er[S][u] = sum_{v in S} e[u][v], Ec[S][x] = sum_{u in S} e[u][x]
  u64 colp[8], rowp[8];
  for (int v = 0; v < K; v++) {
    u64 c = 0, r = 0;
    for (int u = 0; u < K; u++) { c |= (u64)e[u][v] << (8 * u); r |= (u64)e[v][u] << (8 * u); }
    colp[v] = c;
    rowp[v] = r;
  }
  {
    u64 z = 0;
    memcpy(Er[0], &z, 8);
    memcpy(Ec[0], &z, 8);
    for (int S = 1; S < NS; S++) {
      int lb = __builtin_ctz(S), R = S & (S - 1);
      u64 a, b;
      memcpy(&a, Er[R], 8);
      memcpy(&b, Ec[R], 8);
      a += colp[lb];
      b += rowp[lb];
      memcpy(Er[S], &a, 8);
      memcpy(Ec[S], &b, 8);
    }
  }
  u64 G[NS], H[NS];
  G[0] = 1;
  for (int S = 1; S < NS; S++) {
    u64 s = 0;
    const int R = FULL ^ S;
    for (int T = S; T; T &= T - 1) {
      int u = __builtin_ctz(T);
      s += G[S ^ (1 << u)] << Er[R][u];
    }
    G[S] = s;
  }
  H[FULL] = 1;
  for (int S = FULL - 1; S >= 0; S--) {
    u64 s = 0;
    const int R = FULL ^ S;
    for (int T = R; T; T &= T - 1) {
      int u = __builtin_ctz(T);
      s += H[S | (1 << u)] << Er[R ^ (1 << u)][u];
    }
    H[S] = s;
  }
  alignas(64) u64 Hx[NS][8];
  for (int T = 0; T < NS; T++)
    for (int x = 0; x < 8; x++) Hx[T][x] = (x < K) ? H[T | (1 << x)] : 0;
  int A[8];
  for (int x = 0; x < K; x++) { A[x] = Er[FULL ^ (1 << x)][x]; Z[x] = H[1 << x] << A[x]; }
  __m512i erow[8];
  for (int i = 0; i < K; i++) {
    alignas(64) u64 t[8];
    for (int x = 0; x < 8; x++) t[x] = (x < K) ? (u64)e[i][x] : 0;
    erow[i] = _mm512_load_si512((const void*)t);
  }
  __m512i Qv[P];
  for (int p = 0; p < P; p++) Qv[p] = _mm512_setzero_si512();
  for (int S = 0; S < FULL; S++) {
    const int R = FULL & ~S;
    __m512i ecol = _mm512_cvtepu8_epi64(_mm_loadl_epi64((const __m128i*)Ec[S]));
    __m512i gsh = _mm512_srlv_epi64(_mm512_set1_epi64((long long)G[S]), ecol);
    for (int T = R; T; T &= T - 1) {
      int i = __builtin_ctz(T);
      int Ei = Er[R ^ (1 << i)][i];
      __m512i sh = _mm512_sub_epi64(_mm512_set1_epi64(Ei), erow[i]);
      __m512i t = _mm512_mullo_epi64(_mm512_sllv_epi64(gsh, sh), _mm512_load_si512((const void*)Hx[S | (1 << i)]));
      for (int W = T & (T - 1); W; W &= W - 1) {  // j > i, j not in S
        int j = __builtin_ctz(W);
        __mmask8 mk = (__mmask8)(R & ~(1 << i) & ~(1 << j));
        int p = pidx(i, j);
        Qv[p] = _mm512_mask_add_epi64(Qv[p], mk, Qv[p], t);
      }
    }
  }
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int p = pidx(i, j);
      alignas(64) u64 q[8];
      _mm512_store_si512((void*)q, Qv[p]);
      for (int x = 0; x < K; x++) AP[p][x] = (x == i) ? Z[i] : (x == j) ? 0 : (q[x] << A[x]);
    }
}

// statsOf8 for 9 <= K <= 16: top-player lanes split over two 8-lane vectors.
template <int K>
static void statsOf16(const int8_t* d, u64* Z, u64 (*AP)[K]) {
  constexpr int FULL = (1 << K) - 1, NS = 1 << K, P = K * (K - 1) / 2;
  int e[16][16] = {};
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int v = d[pidx(i, j)];
      e[i][j] = v > 0 ? v : 0;
      e[j][i] = v < 0 ? -v : 0;
    }
  static thread_local uint8_t Er[NS][16], Ec[NS][16];
  static thread_local u64 G[NS], H[NS];
  static thread_local u64 Hx[NS][16] __attribute__((aligned(64)));
  for (int u = 0; u < 16; u++) { Er[0][u] = 0; Ec[0][u] = 0; }
  for (int S = 1; S < NS; S++) {
    int lb = __builtin_ctz(S), R = S & (S - 1);
    for (int u = 0; u < 16; u++) { Er[S][u] = Er[R][u] + e[u][lb]; Ec[S][u] = Ec[R][u] + e[lb][u]; }
  }
  G[0] = 1;
  for (int S = 1; S < NS; S++) {
    u64 sum = 0;
    const int R = FULL ^ S;
    for (int T = S; T; T &= T - 1) { int u = __builtin_ctz(T); sum += G[S ^ (1 << u)] << Er[R][u]; }
    G[S] = sum;
  }
  H[FULL] = 1;
  for (int S = FULL - 1; S >= 0; S--) {
    u64 sum = 0;
    const int R = FULL ^ S;
    for (int T = R; T; T &= T - 1) { int u = __builtin_ctz(T); sum += H[S | (1 << u)] << Er[R ^ (1 << u)][u]; }
    H[S] = sum;
  }
  for (int T = 0; T < NS; T++)
    for (int x = 0; x < 16; x++) Hx[T][x] = (x < K) ? H[T | (1 << x)] : 0;
  int A[16];
  for (int x = 0; x < K; x++) { A[x] = Er[FULL ^ (1 << x)][x]; Z[x] = H[1 << x] << A[x]; }
  __m512i erow[16][2];
  for (int i = 0; i < K; i++) {
    alignas(64) u64 t[16];
    for (int x = 0; x < 16; x++) t[x] = (x < K) ? (u64)e[i][x] : 0;
    erow[i][0] = _mm512_load_si512((const void*)t);
    erow[i][1] = _mm512_load_si512((const void*)(t + 8));
  }
  static thread_local __m512i Qv[P][2];
  for (int p = 0; p < P; p++) { Qv[p][0] = _mm512_setzero_si512(); Qv[p][1] = _mm512_setzero_si512(); }
  for (int S = 0; S < FULL; S++) {
    const int R = FULL & ~S;
    __m512i ec0 = _mm512_cvtepu8_epi64(_mm_loadl_epi64((const __m128i*)Ec[S]));
    __m512i ec1 = _mm512_cvtepu8_epi64(_mm_loadl_epi64((const __m128i*)(Ec[S] + 8)));
    __m512i gb = _mm512_set1_epi64((long long)G[S]);
    __m512i g0 = _mm512_srlv_epi64(gb, ec0), g1 = _mm512_srlv_epi64(gb, ec1);
    for (int T = R; T; T &= T - 1) {
      int i = __builtin_ctz(T);
      __m512i ei = _mm512_set1_epi64(Er[R ^ (1 << i)][i]);
      __m512i t0 = _mm512_mullo_epi64(_mm512_sllv_epi64(g0, _mm512_sub_epi64(ei, erow[i][0])),
                                      _mm512_load_si512((const void*)Hx[S | (1 << i)]));
      __m512i t1 = _mm512_mullo_epi64(_mm512_sllv_epi64(g1, _mm512_sub_epi64(ei, erow[i][1])),
                                      _mm512_load_si512((const void*)(Hx[S | (1 << i)] + 8)));
      for (int W = T & (T - 1); W; W &= W - 1) {
        int j = __builtin_ctz(W);
        int mk = R & ~(1 << i) & ~(1 << j);
        int p = pidx(i, j);
        Qv[p][0] = _mm512_mask_add_epi64(Qv[p][0], (__mmask8)(mk & 0xFF), Qv[p][0], t0);
        Qv[p][1] = _mm512_mask_add_epi64(Qv[p][1], (__mmask8)((mk >> 8) & 0xFF), Qv[p][1], t1);
      }
    }
  }
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int p = pidx(i, j);
      alignas(64) u64 q[16];
      _mm512_store_si512((void*)q, Qv[p][0]);
      _mm512_store_si512((void*)(q + 8), Qv[p][1]);
      for (int x = 0; x < K; x++) AP[p][x] = (x == i) ? Z[i] : (x == j) ? 0 : (q[x] << A[x]);
    }
}
#endif

// Generic scalar version of statsOf8 (any K, any V): shared prefix DP G and suffix DP H over V.
template <int K, class V>
static void statsOfG(const int8_t* d, V* Z, V (*AP)[K]) {
  constexpr int FULL = (1 << K) - 1, NS = 1 << K, P = K * (K - 1) / 2;
  int e[K][K];
  for (int i = 0; i < K; i++) e[i][i] = 0;
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int v = d[pidx(i, j)];
      e[i][j] = v > 0 ? v : 0;
      e[j][i] = v < 0 ? -v : 0;
    }
  static thread_local uint8_t Er[NS][K], Ec[NS][K];
  static thread_local V G[NS], H[NS], Qs[P][K];
  for (int u = 0; u < K; u++) { Er[0][u] = 0; Ec[0][u] = 0; }
  for (int S = 1; S < NS; S++) {
    int lb = __builtin_ctz(S), R = S & (S - 1);
    for (int u = 0; u < K; u++) { Er[S][u] = Er[R][u] + e[u][lb]; Ec[S][u] = Ec[R][u] + e[lb][u]; }
  }
  G[0] = 1;
  for (int S = 1; S < NS; S++) {
    V s = 0;
    const int R = FULL ^ S;
    for (int T = S; T; T &= T - 1) { int u = __builtin_ctz(T); s += G[S ^ (1 << u)] << Er[R][u]; }
    G[S] = s;
  }
  H[FULL] = 1;
  for (int S = FULL - 1; S >= 0; S--) {
    V s = 0;
    const int R = FULL ^ S;
    for (int T = R; T; T &= T - 1) { int u = __builtin_ctz(T); s += H[S | (1 << u)] << Er[R ^ (1 << u)][u]; }
    H[S] = s;
  }
  int A[K];
  for (int x = 0; x < K; x++) { A[x] = Er[FULL ^ (1 << x)][x]; Z[x] = H[1 << x] << A[x]; }
  for (int p = 0; p < P; p++)
    for (int x = 0; x < K; x++) Qs[p][x] = 0;
  for (int S = 0; S < FULL; S++) {
    const int R = FULL & ~S;
    for (int T = R; T; T &= T - 1) {
      int i = __builtin_ctz(T);
      int Ei = Er[R ^ (1 << i)][i];
      V t[K];
      for (int X = R ^ (1 << i); X; X &= X - 1) {
        int x = __builtin_ctz(X);
        t[x] = ((G[S] >> Ec[S][x]) << (Ei - e[i][x])) * H[S | (1 << i) | (1 << x)];
      }
      for (int W = T & (T - 1); W; W &= W - 1) {
        int j = __builtin_ctz(W);
        V* q = Qs[pidx(i, j)];
        for (int X = R & ~(1 << i) & ~(1 << j); X; X &= X - 1) { int x = __builtin_ctz(X); q[x] += t[x]; }
      }
    }
  }
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int p = pidx(i, j);
      for (int x = 0; x < K; x++) AP[p][x] = (x == i) ? Z[i] : (x == j) ? (V)0 : (V)(Qs[p][x] << A[x]);
    }
}

// All linear statistics needed by F2: Z_x and A^p_x (top-x weight with i above j), p in pidx order.
template <int K, class V>
static void statsOf(const int8_t* d, V* Z, V (*AP)[K]) {
#ifdef HAVE_STATS8
  if constexpr (K <= 8 && sizeof(V) == 8) {
    statsOf8<K>(d, (u64*)Z, (u64(*)[K])AP);
    return;
  }
  if constexpr (K > 8 && K <= 16 && sizeof(V) == 8) {
    statsOf16<K>(d, (u64*)Z, (u64(*)[K])AP);
    return;
  }
#endif
#ifndef STATS_OLD
  if constexpr (true) {
    statsOfG<K, V>(d, Z, AP);
    return;
  }
#endif
  int A[K];
  V Zr[K];
  static thread_local V Q[K][K][K];
  margins<K, V>(d, A, Zr, Q);
  for (int x = 0; x < K; x++) Z[x] = Zr[x] << A[x];
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      V* a = AP[pidx(i, j)];
      for (int x = 0; x < K; x++) a[x] = (x == i) ? Z[i] : (x == j) ? (V)0 : (V)(Q[x][i][j] << A[x]);
    }
}
// F2 from statistics (positively homogeneous in (Z, AP))
template <int K, class V>
static V F2form(const V* Z, const V (*AP)[K]) {
  constexpr int P = K * (K - 1) / 2;
  V best = 0;
  for (int p = 0; p < P; p++) {
    V v1[K], v2[K];
    for (int x = 0; x < K; x++) { v1[x] = Z[x] + AP[p][x]; v2[x] = 2 * Z[x] - AP[p][x]; }
    V s = Phi<K, V>(v1) + Phi<K, V>(v2);
    if (s > best) best = s;
  }
  return best;
}
template <int K, class V>
static V F2fast(const int8_t* d) {
  constexpr int P = K * (K - 1) / 2;
  V Z[K], AP[P][K];
  statsOf<K, V>(d, Z, AP);
  return F2form<K, V>(Z, AP);
}

// F(d,3) with 1 + P marginal computations: for every order s, c+ W(d+e_p)_s + c- W(d-e_p)_s = 3 W(d)_s, so the
// scaled statistics of d-e_p are 3 stats(d) - c+ stats(d+e_p); F2form is homogeneous, so
// c+ F(d+e_p,2) + c- F(d-e_p,2) = F2form(c+ stats(d+e_p)) + F2form(3 stats(d) - c+ stats(d+e_p)).
template <int K, class V>
static V F3fast(const int8_t* d0) {
  constexpr int P = K * (K - 1) / 2;
  int8_t d[P];
  memcpy(d, d0, P);
  V Z0[K], AP0[P][K], Z1[K], AP1[P][K], Z2[K], AP2[P][K];
  statsOf<K, V>(d, Z0, AP0);
  V best = 0;
  for (int p = 0; p < P; p++) {
    int old = d[p];
    int sg = old >= 0 ? 1 : -1;  // growing move: c = 1
    d[p] = (int8_t)(old + sg);
    statsOf<K, V>(d, Z1, AP1);
    d[p] = (int8_t)old;
    for (int x = 0; x < K; x++) Z2[x] = 3 * Z0[x] - Z1[x];
    for (int q = 0; q < P; q++)
      for (int x = 0; x < K; x++) AP2[q][x] = 3 * AP0[q][x] - AP1[q][x];
    V s = F2form<K, V>(Z1, AP1) + F2form<K, V>(Z2, AP2);
    if (s > best) best = s;
  }
  return best;
}
// c+ / c- factors of the +e_p and -e_p moves from a state with entry t
static inline int cplus(int t) { return t >= 0 ? 1 : 2; }
static inline int cminus(int t) { return t <= 0 ? 1 : 2; }

// F3 from statistics: S0 = stats(y), T[q] = c+(y,q) stats(y+e_q); homogeneous of degree 1.
template <int K, class V>
static V F3form(const V* Z0, const V (*AP0)[K], const V (*TZ)[K], const V (*TA)[K * (K - 1) / 2][K]) {
  constexpr int P = K * (K - 1) / 2;
  V Z2[K], AP2[P][K];
  V best = 0;
  for (int q = 0; q < P; q++) {
    for (int x = 0; x < K; x++) Z2[x] = 3 * Z0[x] - TZ[q][x];
    for (int r = 0; r < P; r++)
      for (int x = 0; x < K; x++) AP2[r][x] = 3 * AP0[r][x] - TA[q][r][x];
    V s = F2form<K, V>(TZ[q], TA[q]) + F2form<K, V>(Z2, AP2);
    if (s > best) best = s;
  }
  return best;
}

// F(d,4) from 1 + P + P(P+1)/2 statistics computations.  With T(p) = c+(d,p) S(d+e_p) and
// U(p,q) = c+(d,p) c+(d+e_p,q) S(d+e_p+e_q) (symmetric in p,q):
//   c+ F(d+e_p,3) = F3form(T(p), {U(p,q)}_q),
//   c- F(d-e_p,3) = F3form(3S(d) - T(p), {V(p,q)}_q), V(p,q) = 3T(q) - U(p,q) (q != p),
//   V(p,p) = c-(d,p) c+(d-e_p,p) S(d),
// all from the identity c+(y,p) W(y+e_p) + c-(y,p) W(y-e_p) = 3 W(y) (per order) applied at y = d, d+e_q.
template <int K, class V>
static V F4fast(const int8_t* d0) {
  constexpr int P = K * (K - 1) / 2;
  struct Buf {
    V Z0[K], A0[P][K];
    V TZ[P][K], TA[P][P][K];
    V UZ[P][P][K], UA[P][P][P][K];
    V VZ[P][K], VA[P][P][K];
    V RZ[K], RA[P][K];
  };
  static thread_local unique_ptr<Buf> bp;
  if (!bp) bp.reset(new Buf);
  Buf& b = *bp;
  int8_t d[P];
  memcpy(d, d0, P);
  statsOf<K, V>(d, b.Z0, b.A0);
  for (int p = 0; p < P; p++) {
    int c = cplus(d[p]);
    d[p]++;
    statsOf<K, V>(d, b.TZ[p], b.TA[p]);
    d[p]--;
    if (c == 2) {
      for (int x = 0; x < K; x++) b.TZ[p][x] *= 2;
      for (int r = 0; r < P; r++) for (int x = 0; x < K; x++) b.TA[p][r][x] *= 2;
    }
  }
  for (int p = 0; p < P; p++)
    for (int q = p; q < P; q++) {
      int c = cplus(d[p]);
      d[p]++;
      c *= cplus(d[q]);
      d[q]++;
      statsOf<K, V>(d, b.UZ[p][q], b.UA[p][q]);
      d[q]--;
      d[p]--;
      if (c != 1) {
        for (int x = 0; x < K; x++) b.UZ[p][q][x] *= c;
        for (int r = 0; r < P; r++) for (int x = 0; x < K; x++) b.UA[p][q][r][x] *= c;
      }
      if (q != p) {
        memcpy(b.UZ[q][p], b.UZ[p][q], sizeof(b.UZ[p][q]));
        memcpy(b.UA[q][p], b.UA[p][q], sizeof(b.UA[p][q]));
      }
    }
  V best = 0;
  for (int p = 0; p < P; p++) {
    V s1 = F3form<K, V>(b.TZ[p], b.TA[p], b.UZ[p], b.UA[p]);
    for (int x = 0; x < K; x++) b.RZ[x] = 3 * b.Z0[x] - b.TZ[p][x];
    for (int r = 0; r < P; r++) for (int x = 0; x < K; x++) b.RA[r][x] = 3 * b.A0[r][x] - b.TA[p][r][x];
    for (int q = 0; q < P; q++) {
      if (q == p) {
        V c = (V)(cminus(d[p]) * cplus(d[p] - 1));
        for (int x = 0; x < K; x++) b.VZ[q][x] = c * b.Z0[x];
        for (int r = 0; r < P; r++) for (int x = 0; x < K; x++) b.VA[q][r][x] = c * b.A0[r][x];
      } else {
        for (int x = 0; x < K; x++) b.VZ[q][x] = 3 * b.TZ[q][x] - b.UZ[p][q][x];
        for (int r = 0; r < P; r++) for (int x = 0; x < K; x++) b.VA[q][r][x] = 3 * b.TA[q][r][x] - b.UA[p][q][r][x];
      }
    }
    V s2 = F3form<K, V>(b.RZ, b.RA, b.VZ, b.VA);
    if (s1 + s2 > best) best = s1 + s2;
  }
  return best;
}

// reference F(d,2): max_p sum_o c_o F1naive(d_o) (self-test only; defined after F1naive)
// reference F(d,1) from 2P leaf evaluations (self-test only)
template <int K, class V>
static V F1naive(const int8_t* d0) {
  constexpr int P = K * (K - 1) / 2;
  int8_t d[P];
  memcpy(d, d0, P);
  V best = 0;
  for (int p = 0; p < P; p++) {
    int old = d[p];
    V s = 0;
    for (int sg = -1; sg <= 1; sg += 2) {
      d[p] = (int8_t)(old + sg);
      V v = leafZ<K, V>(d, nullptr);
      s += abs(old + sg) > abs(old) ? v : (V)(2 * v);
    }
    d[p] = (int8_t)old;
    if (s > best) best = s;
  }
  return best;
}

template <int K, class V>
static V F2naive(const int8_t* d0) {
  constexpr int P = K * (K - 1) / 2;
  int8_t d[P];
  memcpy(d, d0, P);
  V best = 0;
  for (int p = 0; p < P; p++) {
    int old = d[p];
    V s = 0;
    for (int sg = -1; sg <= 1; sg += 2) {
      d[p] = (int8_t)(old + sg);
      V v = F1naive<K, V>(d);
      s += abs(old + sg) > abs(old) ? v : (V)(2 * v);
    }
    d[p] = (int8_t)old;
    if (s > best) best = s;
  }
  return best;
}

template <int K, class V>
static V F3naive(const int8_t* d0) {
  constexpr int P = K * (K - 1) / 2;
  int8_t d[P];
  memcpy(d, d0, P);
  V best = 0;
  for (int p = 0; p < P; p++) {
    int old = d[p];
    V s = 0;
    for (int sg = -1; sg <= 1; sg += 2) {
      d[p] = (int8_t)(old + sg);
      V v = F2fast<K, V>(d);
      s += abs(old + sg) > abs(old) ? v : (V)(2 * v);
    }
    d[p] = (int8_t)old;
    if (s > best) best = s;
  }
  return best;
}

template <int K, class V>
static V F4naive(const int8_t* d0) {
  constexpr int P = K * (K - 1) / 2;
  int8_t d[P];
  memcpy(d, d0, P);
  V best = 0;
  for (int p = 0; p < P; p++) {
    int old = d[p];
    V s = 0;
    for (int sg = -1; sg <= 1; sg += 2) {
      d[p] = (int8_t)(old + sg);
      V v = F3fast<K, V>(d);
      s += abs(old + sg) > abs(old) ? v : (V)(2 * v);
    }
    d[p] = (int8_t)old;
    if (s > best) best = s;
  }
  return best;
}

static inline size_t frange(u64 h, size_t n) { return (size_t)(((u128)h * n) >> 64); }

static size_t rss_mb() {
  FILE* f = fopen("/proc/self/statm", "r");
  long a = 0, b = 0;
  if (f) { if (fscanf(f, "%ld %ld", &a, &b) != 2) b = 0; fclose(f); }
  return (size_t)b * 4096 / (1 << 20);
}

