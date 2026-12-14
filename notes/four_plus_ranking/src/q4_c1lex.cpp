// K=4 ranking at p -> 1/2: W(d,t) = 2^{N-t} E[max_s S_s] under fair coins (optimal adaptive play), and the same
// maximum restricted to strategies that are e-separating (every leaf has at most one order with <= e upsets).
// Exact int64. Usage: c1sep N e
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int N, E;
int perm[24][4], pos_[24][4];      // perm[s][rank] = player; pos_[s][player] = rank
int PI[6], PJ[6], PID[4][4];
int eps[24][6];                    // +1 if s ranks PI above PJ
int relab[24][6], relsgn[24][6];   // relabeling g: pair p -> pair relab, sign
struct H { size_t operator()(const unsigned long long& k) const { return k * 0x9E3779B97F4A7C15ull >> 7; } };
unordered_map<unsigned long long, ll> MV, MS;
struct LV { ll L1, L2, W; bool f; };
unordered_map<unsigned long long, LV> ML;   // key: canonical d (6 x 8 bits) + t
static inline unsigned long long pack(const int* d, int t) { unsigned long long k = t; for (int p = 0; p < 6; p++) k = (k << 8) | (unsigned)(d[p] + 128); return k; }
unsigned long long canon(const int* d, int t) {
  unsigned long long best = ~0ull;
  for (int g = 0; g < 24; g++) { int e[6]; for (int p = 0; p < 6; p++) e[relab[g][p]] = relsgn[g][p] * d[p]; unsigned long long k = pack(e, t); if (k < best) best = k; }
  return best;
}
ll leafmax(const int* d) { int m = INT_MIN; for (int s = 0; s < 24; s++) { int S = 0; for (int p = 0; p < 6; p++) S += eps[s][p] * d[p]; m = max(m, S); } return m; }
int nclose(const int* d, int t) { int c = 0; for (int s = 0; s < 24; s++) { int S = 0; for (int p = 0; p < 6; p++) S += eps[s][p] * d[p]; if ((t - S) / 2 <= E) c++; } return c; }
ll V(int* d, int t) {            // 2^{N-t} * optimal E[max S]
  if (t == N) return leafmax(d);
  unsigned long long k = canon(d, t); auto it = MV.find(k); if (it != MV.end()) return it->second;
  ll best = LLONG_MIN;
  for (int p = 0; p < 6; p++) { d[p]++; ll a = V(d, t + 1); d[p] -= 2; ll b = V(d, t + 1); d[p]++; best = max(best, a + b); }
  MV[k] = best; return best;
}
const ll INF = LLONG_MIN / 4;
ll VS(int* d, int t) {           // same, e-separating strategies only; INF if none
  if (t == N) return nclose(d, t) <= 1 ? leafmax(d) : INF;
  // quick necessary condition: orders with <= e upsets must be separable: volume check skipped
  unsigned long long k = canon(d, t); auto it = MS.find(k); if (it != MS.end()) return it->second;
  ll best = INF;
  for (int p = 0; p < 6; p++) { d[p]++; ll a = VS(d, t + 1); d[p] -= 2; ll b = (a == INF) ? INF : VS(d, t + 1); d[p]++; if (a != INF && b != INF) best = max(best, a + b); }
  MS[k] = best; return best;
}

// near p -> 1 (lexicographic): among e-separating strategies maximize L1 = #leaves with min distance e+1, then
// L2 = #leaves with min distance e+2, then W (sum of max S, the p -> 1/2 first-order objective)
LV VL(int* d, int t) {
  if (t == N) {
    LV v; v.f = nclose(d, t) <= 1; ll m = leafmax(d); int umin = (t - (int)m) / 2;
    v.L1 = (umin == E + 1); v.L2 = (umin == E + 2); v.W = m; return v;
  }
  unsigned long long k = canon(d, t); auto it = ML.find(k); if (it != ML.end()) return it->second;
  LV best; best.f = false; best.L1 = best.L2 = best.W = 0;
  for (int p = 0; p < 6; p++) {
    d[p]++; LV a = VL(d, t + 1); d[p] -= 2; LV b; b.f = false; if (a.f) b = VL(d, t + 1); d[p]++;
    if (!a.f || !b.f) continue;
    LV c; c.f = true; c.L1 = a.L1 + b.L1; c.L2 = a.L2 + b.L2; c.W = a.W + b.W;
    if (!best.f || make_tuple(c.L1, c.L2, c.W) > make_tuple(best.L1, best.L2, best.W)) best = c;
  }
  ML[k] = best; return best;
}
int main(int argc, char** argv) {
  N = atoi(argv[1]); E = atoi(argv[2]);
  int p = 0; for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) { PI[p] = i; PJ[p] = j; PID[i][j] = PID[j][i] = p; p++; }
  int a[4] = {0, 1, 2, 3}, s = 0;
  do { for (int r = 0; r < 4; r++) { perm[s][r] = a[r]; pos_[s][a[r]] = r; } s++; } while (next_permutation(a, a + 4));
  for (int s2 = 0; s2 < 24; s2++) for (int q = 0; q < 6; q++) eps[s2][q] = pos_[s2][PI[q]] < pos_[s2][PJ[q]] ? 1 : -1;
  for (int g = 0; g < 24; g++) for (int q = 0; q < 6; q++) { int i = perm[g][PI[q]], j = perm[g][PJ[q]]; relab[g][q] = PID[i][j]; relsgn[g][q] = i < j ? 1 : -1; }
  int d[6] = {0};
  ll v = V(d, 0);
  ll vs = VS(d, 0);
  LV lv = VL(d, 0);
  printf("N=%d e=%d  lex(p->1, 2 levels): L1=%lld L2=%lld W=%lld  vs  W*=%lld  gap=%lld\n", N, E, lv.L1, lv.L2, lv.W, v, v - lv.W);
  printf("N=%d e=%d  sum_leaves maxS: all=%lld  sep=%lld  (E[maxS]: %.6f vs %.6f)  states %zu %zu\n", N, E, v, vs, v / pow(2.0, N), vs == INF ? -1.0 : vs / pow(2.0, N), MV.size(), MS.size());
}
