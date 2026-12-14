// q4prune.hpp -- volume-bound move pruning for the W solver (Q4, phase 3).
// VB(Z, r): sum of the 2^r largest entries of {Z_x * 2^(r-j), multiplicity C(r,j)} (M5 volume bound, PROVED,
// excessive). In F-units (F(d,r) = 3^r * unnormalised value) it bounds F(d,r) from the top-weights Z(d) alone.
// For a move p at y with growing direction child c1 = y + sg e_p (factor 1) and other child c2 (factor c2),
// c1 Z(c1) = Z(y) + A^p or 2Z(y) - A^p and c2 Z(c2) = 3 Z(y) - Z(c1) (linear-statistics identity), so the
// move's value is bounded by VB(Zc1, r-1) + VB(Zc2, r-1) from the parent's statistics alone.
#pragma once
#include "core.hpp"
#include "q4stats.hpp"
#ifdef Q4_COUNTERS
#define Q4CNT(c, v) (c).fetch_add((v), memory_order_relaxed)
#else
#define Q4CNT(c, v) ((void)0)
#endif

static bool g_frechet = true;
static atomic<unsigned long long> g_f3calls{0}, g_f3evals{0}, g_r4states{0}, g_r4evals{0}, g_lazyfill{0}, g_t2stats{0}, g_t2prune{0};

template <int K, class V>
static inline V VBr(const V* Z, int r) {
  static const int C[6][6] = {{1}, {1, 1}, {1, 2, 1}, {1, 3, 3, 1}, {1, 4, 6, 4, 1}, {1, 5, 10, 10, 5, 1}};
  V z[K];
  for (int x = 0; x < K; x++) z[x] = Z[x];
  // top min(K, 2^r) players suffice
  int t = min(K, 1 << r);
  for (int i = 0; i < t; i++) {
    int bi = i;
    for (int j = i + 1; j < K; j++)
      if (z[j] > z[bi]) bi = j;
    V tmp = z[i]; z[i] = z[bi]; z[bi] = tmp;
  }
  // entries: for j=0..r, value z[x] << (r-j) mult C(r,j); merge greedily
  struct E { V v; int m; };
  E e[16 * 6];
  int n = 0;
  for (int x = 0; x < t; x++)
    for (int j = 0; j <= r; j++) e[n++] = {(V)(z[x] << (r - j)), C[r][j]};
  for (int i = 1; i < n; i++) {
    E k = e[i];
    int j = i - 1;
    while (j >= 0 && e[j].v < k.v) { e[j + 1] = e[j]; j--; }
    e[j + 1] = k;
  }
  int need = 1 << r;
  V s = 0;
  for (int i = 0; i < n && need; i++) {
    int take = min(need, e[i].m);
    s += e[i].v * (V)take;
    need -= take;
  }
  return s;
}

static bool g_lanes = true;
static atomic<unsigned long long> g_lane_calls{0}, g_lane_full{0};
// statistics of a state whose children's F2 will be evaluated (parent of r = 2 evaluations): lanes = players with
// 4 Z_x >= Z_(2) (covers the candidates of both children of every move, whose Z lie in [Z, 2Z]).
template <int K, class V>
static void statsParent(const int8_t* d, V* Z, V (*AP)[K]) {
  if constexpr (K >= 9 && sizeof(V) == 8) {
    if (g_lanes) {
      int cand[16];
      Q4CNT(g_lane_calls, 1);
      if (statsOfL<K>(d, (u64*)Z, (u64(*)[K])AP, cand, 0, 2) > 8) Q4CNT(g_lane_full, 1);
      return;
    }
  }
  statsOf<K, V>(d, Z, AP);
}
// statistics of a child whose own F2 (scaled Z1) and its sibling's F2 (scaled Z2) are evaluated
template <int K, class V>
static void statsChild(const int8_t* d, const V* Z1, const V* Z2, V* Zout, V (*AP)[K]) {
  if constexpr (K >= 9 && sizeof(V) == 8) {
    if (g_lanes) {
      int c1[16], c2[16], cand[16];
      int n1 = candidatesOf<K>((const u64*)Z1, 1, c1), n2 = candidatesOf<K>((const u64*)Z2, 1, c2);
      unsigned m = 0;
      for (int a = 0; a < n1; a++) m |= 1u << c1[a];
      for (int a = 0; a < n2; a++) m |= 1u << c2[a];
      int nc = 0;
      for (int x = 0; x < K; x++) if (m >> x & 1) cand[nc++] = x;
      Q4CNT(g_lane_calls, 1);
      if (nc > 8) Q4CNT(g_lane_full, 1);
      statsOfL<K>(d, (u64*)Zout, (u64(*)[K])AP, cand, nc, 0);
      return;
    }
  }
  statsOf<K, V>(d, Zout, AP);
}
// zero (filler) the entries of players that are not candidates of a state with scaled top-weights Zs
template <int K, class V>
static void maskNonCand(const V* Zs, V (*AP)[K]) {
  if constexpr (K >= 9) {
    V m1 = 0, m2 = 0;
    for (int x = 0; x < K; x++) { if (Zs[x] > m1) { m2 = m1; m1 = Zs[x]; } else if (Zs[x] > m2) m2 = Zs[x]; }
    constexpr int P = K * (K - 1) / 2;
    for (int x = 0; x < K; x++)
      if (2 * Zs[x] < m2)
        for (int q = 0; q < P; q++) AP[q][x] = 0;
  }
}
// Move bounds for F(y,3) from the statistics of y: ub[p] = VB(Zc1,2) + VB(Zc2,2); returns max_p ub[p] (an upper
// bound on F(y,3)), ord = moves by decreasing bound.
template <int K, class V>
static V F3bounds(const int8_t* d, const V* Z0, const V (*AP0)[K], V* ub, int* ord) {
  constexpr int P = K * (K - 1) / 2;
  V mx = 0;
  for (int p = 0; p < P; p++) {
    int old = d[p];
    V c1[K], c2[K];
    for (int x = 0; x < K; x++) {
      c1[x] = old >= 0 ? Z0[x] + AP0[p][x] : 2 * Z0[x] - AP0[p][x];
      c2[x] = 3 * Z0[x] - c1[x];
    }
    ub[p] = VBr<K, V>(c1, 2) + VBr<K, V>(c2, 2);
    if (ub[p] > mx) mx = ub[p];
    ord[p] = p;
  }
  sort(ord, ord + P, [&](int a, int b) { return ub[a] > ub[b] || (ub[a] == ub[b] && a < b); });
  return mx;
}
// Second-tier bound for one move p at y (exact algebra, no new statistics): with chi(s) = 1 iff s agrees with the
// growing child's result, the scaled child statistics are Z1 = Z + B, A1^q = A^q + C^q, Z2 = 2Z - B, A2^q = 2A^q - C^q,
// B_x = sum_{top x, chi} w, C^q_x = sum_{top x, chi, q-oriented} w. C^q_x is unknown but lies in the Frechet interval
// [max(0, B_x + A^q_x - Z_x), min(B_x, A^q_x)] (exact for q = p). Phi is coordinatewise nondecreasing, so
// F2(child) = max_q Phi(Z1 + A1^q) + Phi(2 Z1 - A1^q) <= max_q Phi(Z1 + A^q + hi) + Phi(2 Z1 - A^q - lo), same for child 2.
static atomic<unsigned long long> g_fr_tests{0}, g_fr_prunes{0};
template <int K, class V>
static V F3moveFrechet(const int8_t* d, const V* Z0, const V (*AP0)[K], int p) {
  constexpr int P = K * (K - 1) / 2;
  const int old = d[p];
  V B[K], Z1[K], Z2[K];
  for (int x = 0; x < K; x++) {
    B[x] = old >= 0 ? AP0[p][x] : Z0[x] - AP0[p][x];
    Z1[x] = Z0[x] + B[x];
    Z2[x] = 2 * Z0[x] - B[x];
  }
  V u1 = 0, u2 = 0;
  for (int q = 0; q < P; q++) {
    V a1[K], b1[K], a2[K], b2[K];
    for (int x = 0; x < K; x++) {
      V a = AP0[q][x], lo, hi;
      if (q == p) {
        lo = hi = (old >= 0) ? B[x] : (V)0;
      } else {
        V t = B[x] + a;
        lo = t > Z0[x] ? t - Z0[x] : (V)0;
        hi = B[x] < a ? B[x] : a;
      }
      a1[x] = Z1[x] + a + hi;
      b1[x] = 2 * Z1[x] - a - lo;
      a2[x] = Z2[x] + 2 * a - lo;
      b2[x] = 2 * Z2[x] - 2 * a + hi;
    }
    V t1 = Phi<K, V>(a1) + Phi<K, V>(b1);
    V t2 = Phi<K, V>(a2) + Phi<K, V>(b2);
    if (t1 > u1) u1 = t1;
    if (t2 > u2) u2 = t2;
  }
  return u1 + u2;
}

// Q4 upper-bound mode: bound on F(s,4) from the statistics of s alone. For move p the children c1, c2 (r = 3) have
// exact Z and per-pair statistics in the Frechet intervals of F3moveFrechet; F(c,3) <= max_q VB(gc_q1,2) + VB(gc_q2,2)
// and VB(.,2) is coordinatewise nondecreasing, so the same algebra with VB(.,2) in place of Phi bounds F(c1,3)+F(c2,3).
template <int K, class V>
static V F4moveFrechetVB(const int8_t* d, const V* Z0, const V (*AP0)[K], int p) {
  constexpr int P = K * (K - 1) / 2;
  const int old = d[p];
  V B[K], Z1[K], Z2[K];
  for (int x = 0; x < K; x++) {
    B[x] = old >= 0 ? AP0[p][x] : Z0[x] - AP0[p][x];
    Z1[x] = Z0[x] + B[x];
    Z2[x] = 2 * Z0[x] - B[x];
  }
  V u1 = 0, u2 = 0;
  for (int q = 0; q < P; q++) {
    V a1[K], b1[K], a2[K], b2[K];
    for (int x = 0; x < K; x++) {
      V a = AP0[q][x], lo, hi;
      if (q == p) {
        lo = hi = (old >= 0) ? B[x] : (V)0;
      } else {
        V t = B[x] + a;
        lo = t > Z0[x] ? t - Z0[x] : (V)0;
        hi = B[x] < a ? B[x] : a;
      }
      a1[x] = Z1[x] + a + hi;
      b1[x] = 2 * Z1[x] - a - lo;
      a2[x] = Z2[x] + 2 * a - lo;
      b2[x] = 2 * Z2[x] - 2 * a + hi;
    }
    V t1 = VBr<K, V>(a1, 2) + VBr<K, V>(b1, 2);
    V t2 = VBr<K, V>(a2, 2) + VBr<K, V>(b2, 2);
    if (t1 > u1) u1 = t1;
    if (t2 > u2) u2 = t2;
  }
  return u1 + u2;
}
template <int K, class V>
static V UB4frechet(const int8_t* d, const V* Z0, const V (*AP0)[K]) {
  constexpr int P = K * (K - 1) / 2;
  V best = 0;
  for (int p = 0; p < P; p++) {
    V u = F4moveFrechetVB<K, V>(d, Z0, AP0, p);
    if (u > best) best = u;
  }
  return best;
}

// Upper bound on F(y,3) tighter than max_p ub[p]: per move min(VB(c1,2)+VB(c2,2), Frechet bound), moves in decreasing
// ub order, stopping once ub cannot beat the best (both are valid upper bounds on F2(c1)+F2(c2)).
template <int K, class V>
static V F3boundTight(const int8_t* d, const V* Z0, const V (*AP0)[K], const V* ub, const int* ord) {
  constexpr int P = K * (K - 1) / 2;
  V best = 0;
  for (int k = 0; k < P; k++) {
    int p = ord[k];
    if (ub[p] <= best) break;
    V f = F3moveFrechet<K, V>(d, Z0, AP0, p);
    V u = f < ub[p] ? f : ub[p];
    if (u > best) best = u;
  }
  return best;
}
// exact F(y,3) given the statistics of y and the bounds from F3bounds
template <int K, class V>
static V F3eval(const int8_t* d0, const V* Z0, const V (*AP0)[K], const V* ub, const int* ord) {
  constexpr int P = K * (K - 1) / 2;
  int8_t d[P];
  memcpy(d, d0, P);
  V Z1[K], AP1[P][K], Z2[K], AP2[P][K];
  V best = 0;
  unsigned long long ev = 0;
  for (int k = 0; k < P; k++) {
    int p = ord[k];
    if (ub[p] <= best) break;
    if (g_frechet && best > 0) {
      Q4CNT(g_fr_tests, 1);
      if (F3moveFrechet<K, V>(d, Z0, AP0, p) <= best) { Q4CNT(g_fr_prunes, 1); continue; }
    }
    int old = d[p];
    int sg = old >= 0 ? 1 : -1;
    d[p] = (int8_t)(old + sg);
    {
      V Z1p[K], Z2p[K];
      for (int x = 0; x < K; x++) {
        Z1p[x] = old >= 0 ? Z0[x] + AP0[p][x] : 2 * Z0[x] - AP0[p][x];
        Z2p[x] = 3 * Z0[x] - Z1p[x];
      }
      statsChild<K, V>(d, Z1p, Z2p, Z1, AP1);
    }
    d[p] = (int8_t)old;
    ev++;
    for (int x = 0; x < K; x++) Z2[x] = 3 * Z0[x] - Z1[x];
    for (int q = 0; q < P; q++)
      for (int x = 0; x < K; x++) AP2[q][x] = 3 * AP0[q][x] - AP1[q][x];
    if constexpr (K >= 9) { maskNonCand<K, V>(Z1, AP1); maskNonCand<K, V>(Z2, AP2); }
    V s = F2form<K, V>(Z1, AP1) + F2form<K, V>(Z2, AP2);
    if (s > best) best = s;
  }
  Q4CNT(g_f3calls, 1);
  Q4CNT(g_f3evals, ev);
  return best;
}
// F(d,3) with moves ordered by their VB(.,2) bound and pruned once the bound cannot beat the best value (exact).
template <int K, class V>
static V F3pruned(const int8_t* d) {
  constexpr int P = K * (K - 1) / 2;
  V Z0[K], AP0[P][K], ub[P];
  int ord[P];
  statsParent<K, V>(d, Z0, AP0);
  F3bounds<K, V>(d, Z0, AP0, ub, ord);
  return F3eval<K, V>(d, Z0, AP0, ub, ord);
}
