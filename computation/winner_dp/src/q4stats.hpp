// q4stats.hpp -- statistics (Z, A^p) restricted to "candidate" top players (Q4, phase 3), 9 <= K <= 16.
// Same algorithm as statsOf8 in core.hpp (prefix DP G, suffix DP H, lanes over the top player x):
//   A^{(i,j)}_x = 2^{A_x} sum_{S <= V\{x,i,j}} g_x(S) 2^{E_i(V\S\{i,x})} h_x(S u {i}),
// g_x(S) = G(S) >> sum_{u in S} e[u][x], h_x(T) = H(T u {x}); but lane l holds top player cand[l] (up to 16 lanes in
// NV = 1 or 2 vectors) and the loop runs i outer / S inner so the accumulators of the pairs (i, j>i) stay in
// registers. Z_x is computed for every x. AP[p][x] is exact for x in cand and for x in {i, j} (Z_i, 0); other
// entries are set to 0 (a filler in [0, Z_x]).
// Why fillers are harmless (exact algebra): F2form/Phi read only the two largest entries of Z + A^q and 2Z - A^q,
// both >= Z coordinatewise, so their two largest entries are >= Z_(1), Z_(2), attained by players a != b. A player x
// with 2 Z_x < Z_(2) has entries <= 2 Z_x < Z_(2): never among the two largest, whatever A^q_x in [0, Z_x] is used.
#pragma once
#include "core.hpp"
#include <immintrin.h>
#include <utility>

// candidates for a state with top-weight vector Zs: mult*2*Zs_x >= Zs_(2) (mult = 1: the state's own F2 evaluation;
// mult = 2: a parent whose children have Z in [Z, 2Z])
template <int K>
static int candidatesOf(const u64* Zs, int mult, int* cand) {
  u64 m1 = 0, m2 = 0;
  for (int x = 0; x < K; x++) {
    if (Zs[x] > m1) { m2 = m1; m1 = Zs[x]; } else if (Zs[x] > m2) m2 = Zs[x];
  }
  int n = 0;
  for (int x = 0; x < K; x++)
    if ((u64)(2 * mult) * Zs[x] >= m2) cand[n++] = x;
  return n;
}

template <int K>
struct StatsWork {
  static constexpr int NS = 1 << K;
  uint8_t Er[NS][16] __attribute__((aligned(64)));
  uint8_t Ec[NS][16] __attribute__((aligned(64)));
  u64 G[NS], H[NS];
  u64 Hx[NS][16] __attribute__((aligned(64)));
};

template <int K, int NV>
static void statsLanesCore(const int (*e)[16], StatsWork<K>& w, const u64* Z, const int* A, u64 (*AP)[K],
                           const int* cand, int nc) {
  constexpr int FULL = (1 << K) - 1, NS = 1 << K, P = K * (K - 1) / 2;
  // Ec[S][l] = sum_{u in S} e[u][cand[l]] (SWAR, 8 lanes per word)
  {
    u64 rowp[16][2];
    for (int v = 0; v < K; v++) {
      u64 r0 = 0, r1 = 0;
      for (int l = 0; l < nc && l < 8; l++) r0 |= (u64)e[v][cand[l]] << (8 * l);
      for (int l = 8; l < nc; l++) r1 |= (u64)e[v][cand[l]] << (8 * (l - 8));
      rowp[v][0] = r0; rowp[v][1] = r1;
    }
    memset(w.Ec[0], 0, 16);
    for (int S = 1; S < NS; S++) {
      int lb = __builtin_ctz(S), R = S & (S - 1);
      u64 b0, b1;
      memcpy(&b0, w.Ec[R], 8); memcpy(&b1, w.Ec[R] + 8, 8);
      b0 += rowp[lb][0]; b1 += rowp[lb][1];
      memcpy(w.Ec[S], &b0, 8); memcpy(w.Ec[S] + 8, &b1, 8);
    }
  }
  unsigned cmask = 0;
  for (int l = 0; l < nc; l++) cmask |= 1u << cand[l];
  for (int T = 0; T < NS; T++)
    for (int l = 0; l < 8 * NV; l++) w.Hx[T][l] = (l < nc) ? w.H[T | (1 << cand[l])] : 0;
  __m512i erow[16][NV];
  for (int i = 0; i < K; i++) {
    alignas(64) u64 t[16];
    for (int l = 0; l < 16; l++) t[l] = (l < nc) ? (u64)e[i][cand[l]] : 0;
    for (int v = 0; v < NV; v++) erow[i][v] = _mm512_load_si512((const void*)(t + 8 * v));
  }
  alignas(64) u64 Qs[P][16];
  for (int i = 0; i < K; i++) {
    __m512i acc[16][NV];
#pragma GCC unroll 16
    for (int j = 0; j < 16; j++)
      for (int v = 0; v < NV; v++) acc[j][v] = _mm512_setzero_si512();
    const int bi = 1 << i;
    for (int S = 0; S < FULL; S++) {
      if (S & bi) continue;
      const int R = FULL & ~S;
      unsigned li = _pext_u32((unsigned)(R & ~bi), cmask);
      if (!li) continue;
      int Ei = w.Er[R ^ bi][i];
      __m512i gb = _mm512_set1_epi64((long long)w.G[S]);
      __m512i eiv = _mm512_set1_epi64(Ei);
      __m512i t[NV];
      for (int v = 0; v < NV; v++) {
        __m512i ecol = _mm512_cvtepu8_epi64(_mm_loadl_epi64((const __m128i*)(w.Ec[S] + 8 * v)));
        __m512i gsh = _mm512_srlv_epi64(gb, ecol);
        __m512i sh = _mm512_sub_epi64(eiv, erow[i][v]);
        t[v] = _mm512_maskz_mullo_epi64((__mmask8)(li >> (8 * v)), _mm512_sllv_epi64(gsh, sh),
                                        _mm512_load_si512((const void*)(w.Hx[S | bi] + 8 * v)));
      }
#pragma GCC unroll 16
      for (int j = 0; j < 16; j++)
        if (j > i && j < K) {
          __mmask8 m = (__mmask8)(((R >> j) & 1) ? 0xFF : 0);
          for (int v = 0; v < NV; v++) acc[j][v] = _mm512_mask_add_epi64(acc[j][v], m, acc[j][v], t[v]);
        }
    }
#pragma GCC unroll 16
    for (int j = 0; j < 16; j++)
      if (j > i && j < K)
        for (int v = 0; v < NV; v++) _mm512_store_si512((void*)(Qs[pidx(i, j)] + 8 * v), acc[j][v]);
  }
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int p = pidx(i, j);
      const u64* q = Qs[p];
      for (int x = 0; x < K; x++) AP[p][x] = 0;
      for (int l = 0; l < nc; l++) { int x = cand[l]; AP[p][x] = q[l] << A[x]; }
      AP[p][i] = Z[i];
      AP[p][j] = 0;
    }
}

// one row i = I of the FP64 accumulation: S runs over subsets of V \ {I} (pdep), accumulators for pairs (I, J), J > I,
// fully unrolled at compile time.
template <int K, int NV, int I>
static inline void accumRowD(const StatsWork<K>& w, const double* GD, const double (*HxD)[16], const double (*EcD)[16],
                             const __m512d* erowI, unsigned cmask, double (*Qs)[16]) {
  constexpr int FULL = (1 << K) - 1, bi = 1 << I, NJ = K - 1 - I;
  if constexpr (NJ <= 0) {
    return;
  } else {
    __m512d acc[NJ][NV];
    for (int a = 0; a < NJ; a++)
      for (int v = 0; v < NV; v++) acc[a][v] = _mm512_setzero_pd();
    const unsigned others = (unsigned)(FULL & ~bi);
    for (unsigned c = 0; c < (1u << (K - 1)); c++) {
      const unsigned S = _pdep_u32(c, others);
      const unsigned R = (unsigned)FULL & ~S;
      const unsigned li = _pext_u32(R & ~(unsigned)bi, cmask);
      if (!li) continue;
      const __m512d gb = _mm512_set1_pd(GD[S]);
      const __m512d eiv = _mm512_set1_pd((double)w.Er[R ^ bi][I]);
      __m512d t[NV];
      for (int v = 0; v < NV; v++) {
        __m512d ex = _mm512_add_pd(_mm512_add_pd(eiv, erowI[v]), _mm512_load_pd(EcD[S] + 8 * v));
        __m512d prod = _mm512_mul_pd(gb, _mm512_load_pd(HxD[S | bi] + 8 * v));
        t[v] = _mm512_maskz_scalef_pd((__mmask8)(li >> (8 * v)), prod, ex);
      }
      [&]<int... J>(std::integer_sequence<int, J...>) {
        ((acc[J][0] = _mm512_mask_add_pd(acc[J][0], (__mmask8)(0u - ((R >> (I + 1 + J)) & 1u)), acc[J][0], t[0])), ...);
        if constexpr (NV == 2)
          ((acc[J][NV - 1] = _mm512_mask_add_pd(acc[J][NV - 1], (__mmask8)(0u - ((R >> (I + 1 + J)) & 1u)), acc[J][NV - 1], t[NV - 1])), ...);
      }(std::make_integer_sequence<int, NJ>{});
    }
    for (int a = 0; a < NJ; a++)
      for (int v = 0; v < NV; v++) _mm512_store_pd(Qs[pidx(I, I + 1 + a)] + 8 * v, acc[a][v]);
  }
}
// FP64 variant of statsLanesCore: every term and partial sum is an integer below 2^53 (asserted by the caller via
// Z_max < 2^52), so double arithmetic is exact. t = G[S] * 2^(Ei - e[i][x] - Ec[S][x]) * H[S u {i,x}] (the shifted
// integer form is an exact division/multiplication by powers of two).
template <int K, int NV>
static void statsLanesCoreD(const int (*e)[16], StatsWork<K>& w, const u64* Z, const int* A, u64 (*AP)[K],
                            const int* cand, int nc) {
  constexpr int FULL = (1 << K) - 1, NS = 1 << K, P = K * (K - 1) / 2;
  static thread_local double HxD[NS][16] __attribute__((aligned(64)));
  static thread_local double GD[NS];
  static thread_local double EcD[NS][16] __attribute__((aligned(64)));
  // EcD[S][l] = -sum_{u in S} e[u][cand[l]]
  {
    double rowd[16][16];
    for (int v = 0; v < K; v++)
      for (int l = 0; l < 16; l++) rowd[v][l] = (l < nc) ? (double)e[v][cand[l]] : 0.0;
    for (int l = 0; l < 16; l++) EcD[0][l] = 0.0;
    for (int S = 1; S < NS; S++) {
      int lb = __builtin_ctz(S), R = S & (S - 1);
      for (int l = 0; l < 8 * NV; l++) EcD[S][l] = EcD[R][l] - rowd[lb][l];
    }
  }
  unsigned cmask = 0;
  for (int l = 0; l < nc; l++) cmask |= 1u << cand[l];
  for (int T = 0; T < NS; T++) {
    GD[T] = (double)w.G[T];
    for (int l = 0; l < 8 * NV; l++) HxD[T][l] = (l < nc) ? (double)w.H[T | (1 << cand[l])] : 0.0;
  }
  __m512d erow[16][NV];
  for (int i = 0; i < K; i++) {
    alignas(64) double t[16];
    for (int l = 0; l < 16; l++) t[l] = (l < nc) ? -(double)e[i][cand[l]] : 0.0;
    for (int v = 0; v < NV; v++) erow[i][v] = _mm512_load_pd(t + 8 * v);
  }
  alignas(64) double Qs[P][16];
  [&]<int... I>(std::integer_sequence<int, I...>) {
    (accumRowD<K, NV, I>(w, GD, HxD, EcD, erow[I], cmask, Qs), ...);
  }(std::make_integer_sequence<int, K>{});
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int p = pidx(i, j);
      const double* q = Qs[p];
      for (int x = 0; x < K; x++) AP[p][x] = 0;
      for (int l = 0; l < nc; l++) { int x = cand[l]; AP[p][x] = ((u64)q[l]) << A[x]; }
      AP[p][i] = Z[i];
      AP[p][j] = 0;
    }
}
static bool g_fp64 = true;
// mult > 0: candidates chosen from the computed Z with that multiplier (cand is output); mult == 0: cand given.
// Returns the number of lanes used.
template <int K>
static int statsOfL(const int8_t* d, u64* Z, u64 (*AP)[K], int* cand, int nc, int mult) {
  constexpr int FULL = (1 << K) - 1, NS = 1 << K;
  static thread_local unique_ptr<StatsWork<K>> wp;
  if (!wp) wp.reset(new StatsWork<K>);
  StatsWork<K>& w = *wp;
  int e[16][16] = {};
  for (int j = 1; j < K; j++)
    for (int i = 0; i < j; i++) {
      int v = d[pidx(i, j)];
      e[i][j] = v > 0 ? v : 0;
      e[j][i] = v < 0 ? -v : 0;
    }
  {  // Er[S][u] = sum_{v in S} e[u][v] (SWAR, two 8-byte words)
    u64 colp[16][2];
    for (int v = 0; v < K; v++) {
      u64 c0 = 0, c1 = 0;
      for (int u = 0; u < 8 && u < K; u++) c0 |= (u64)e[u][v] << (8 * u);
      for (int u = 8; u < K; u++) c1 |= (u64)e[u][v] << (8 * (u - 8));
      colp[v][0] = c0; colp[v][1] = c1;
    }
    memset(w.Er[0], 0, 16);
    for (int S = 1; S < NS; S++) {
      int lb = __builtin_ctz(S), R = S & (S - 1);
      u64 a0, a1;
      memcpy(&a0, w.Er[R], 8); memcpy(&a1, w.Er[R] + 8, 8);
      a0 += colp[lb][0]; a1 += colp[lb][1];
      memcpy(w.Er[S], &a0, 8); memcpy(w.Er[S] + 8, &a1, 8);
    }
  }
  w.G[0] = 1;
  for (int S = 1; S < NS; S++) {
    u64 s = 0;
    const int R = FULL ^ S;
    for (int T = S; T; T &= T - 1) { int u = __builtin_ctz(T); s += w.G[S ^ (1 << u)] << w.Er[R][u]; }
    w.G[S] = s;
  }
  w.H[FULL] = 1;
  for (int S = FULL - 1; S >= 0; S--) {
    u64 s = 0;
    const int R = FULL ^ S;
    for (int T = R; T; T &= T - 1) { int u = __builtin_ctz(T); s += w.H[S | (1 << u)] << w.Er[R ^ (1 << u)][u]; }
    w.H[S] = s;
  }
  int A[16];
  for (int x = 0; x < K; x++) { A[x] = w.Er[FULL ^ (1 << x)][x]; Z[x] = w.H[1 << x] << A[x]; }
  if (mult > 0) nc = candidatesOf<K>(Z, mult, cand);
  u64 zmax = 0;
  for (int x = 0; x < K; x++) zmax = Z[x] > zmax ? Z[x] : zmax;
  if (g_fp64 && zmax < (1ULL << 52)) {
    if (nc <= 8) statsLanesCoreD<K, 1>(e, w, Z, A, AP, cand, nc);
    else statsLanesCoreD<K, 2>(e, w, Z, A, AP, cand, nc);
    return nc;
  }
  if (nc <= 8) statsLanesCore<K, 1>(e, w, Z, A, AP, cand, nc);
  else statsLanesCore<K, 2>(e, w, Z, A, AP, cand, nc);
  return nc;
}
