// lenv.cpp: second, independent envelope DP for the ranking objective (K = 4, 5).
// State: r games left and the truncated landscape D_s = (S* - S_s)/2 over all K! orders, entries > r-1 dropped
// (stored as 255); canonical form = lexicographically smallest image under player relabelling and reversal.
// Value: the set of leaf-count vectors F (F[i] = #leaves with i steps raising the maximum) of strategies that may be
// optimal for some w = p/q > 1; a vector is removed only if another one is >= it for all w > 1
// (tail-sum dominance, or nonnegative coefficients of the difference after w = 1 + t; the difference vanishes at w=1).
// Usage: lenv K N  -> prints, for every n <= N, the number of surviving root vectors and the vectors.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint64_t u64; typedef __int128 i128;
static int K, NO, NP;
static vector<vector<int>> ord;          // ord[s] = players best first
static vector<vector<signed char>> sg;   // sg[s][m] = +1 if first player of pair m is above in s
static vector<pair<int, int>> pr;
static vector<vector<int>> gimg;         // gimg[g][s] = image order of s
typedef vector<u64> Poly;
typedef vector<Poly> PSet;
static vector<unordered_map<string, PSet>> memo;
static i128 Bn[70][70];
static long nstates = 0, nmulti = 0;

static string canon(const string& D) {
  string best;
  string c(NO, 0);
  for (auto& im : gimg) {
    for (int s = 0; s < NO; s++) c[im[s]] = D[s];
    if (best.empty() || c < best) best = c;
  }
  return best;
}
// b >= a for all w > 1 ?
static bool dominates(const Poly& b, const Poly& a) {
  int n = (int)a.size();
  // tail sums
  i128 tb = 0, ta = 0; bool sd = true;
  for (int i = n - 1; i >= 0; i--) { tb += b[i]; ta += a[i]; if (tb < ta) { sd = false; break; } }
  if (sd) return true;
  // h(w) = sum (b_i - a_i) w^i = (w - 1) g(w), g_j = sum_{i > j} (b_i - a_i); check g(1+t) coefficients >= 0
  vector<i128> g(n - 1);
  i128 acc = 0; for (int j = n - 2; j >= 0; j--) { acc += (i128)b[j + 1] - (i128)a[j + 1]; g[j] = acc; }
  for (int k = 0; k < n - 1; k++) { i128 c = 0; for (int j = k; j < n - 1; j++) c += g[j] * Bn[j][k]; if (c < 0) return false; }
  return true;
}
static const PSet& V(const string& D, int r) {
  auto it = memo[r].find(D);
  if (it != memo[r].end()) return it->second;
  PSet res;
  if (r == 0) { res.push_back(Poly(1, 1)); }
  else {
    PSet cand;
    for (int m = 0; m < NP; m++) {
      const PSet* ch[2]; int up[2];
      for (int oi = 0; oi < 2; oi++) {
        int o = oi ? -1 : 1; bool u = false;
        for (int s = 0; s < NO; s++) if ((unsigned char)D[s] == 0 && o * sg[s][m] > 0) { u = true; break; }
        int delta = u ? 1 : -1; up[oi] = u;
        string E(NO, (char)255);
        for (int s = 0; s < NO; s++) { int x = (unsigned char)D[s]; if (x == 255) continue;
          int y = x + (delta - o * sg[s][m]) / 2; if (y <= r - 2) E[s] = (char)y; }
        ch[oi] = &V(canon(E), r - 1);
      }
      for (auto& f1 : *ch[0]) for (auto& f2 : *ch[1]) {
        Poly f(r + 1, 0);
        for (int i = 0; i < r; i++) { f[i + up[0]] += f1[i]; f[i + up[1]] += f2[i]; }
        cand.push_back(f);
      }
    }
    sort(cand.begin(), cand.end()); cand.erase(unique(cand.begin(), cand.end()), cand.end());
    vector<char> dead(cand.size(), 0);
    for (size_t a = 0; a < cand.size(); a++) for (size_t b = 0; b < cand.size() && !dead[a]; b++)
      if (a != b && !dead[b] && dominates(cand[b], cand[a])) dead[a] = 1;
    for (size_t a = 0; a < cand.size(); a++) if (!dead[a]) res.push_back(cand[a]);
    if (res.size() > 1) nmulti++;
  }
  nstates++;
  return memo[r].emplace(D, move(res)).first->second;
}
int main(int argc, char** argv) {
  K = atoi(argv[1]); int N = atoi(argv[2]);
  for (int i = 0; i < 70; i++) { Bn[i][0] = 1; for (int j = 1; j <= i; j++) Bn[i][j] = Bn[i - 1][j - 1] + (j < i ? Bn[i - 1][j] : 0); }
  vector<int> p(K); for (int i = 0; i < K; i++) p[i] = i;
  do ord.push_back(p); while (next_permutation(p.begin(), p.end()));
  NO = (int)ord.size();
  for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) pr.push_back({i, j});
  NP = (int)pr.size();
  for (auto& s : ord) { vector<int> pos(K); for (int t = 0; t < K; t++) pos[s[t]] = t; vector<signed char> v(NP);
    for (int m = 0; m < NP; m++) v[m] = pos[pr[m].first] < pos[pr[m].second] ? 1 : -1; sg.push_back(v); }
  vector<int> pi(K); for (int i = 0; i < K; i++) pi[i] = i;
  do for (int rev = 0; rev < 2; rev++) { vector<int> im(NO);
      for (int s = 0; s < NO; s++) { vector<int> t(K); for (int u = 0; u < K; u++) t[u] = pi[ord[s][u]]; if (rev) reverse(t.begin(), t.end());
        im[s] = (int)(find(ord.begin(), ord.end(), t) - ord.begin()); }
      gimg.push_back(im); }
  while (next_permutation(pi.begin(), pi.end()));
  memo.resize(N + 1);
  for (int n = 1; n <= N; n++) {
    string D0(NO, 0);
    const PSet& R = V(canon(D0), n);
    int dom = -1;
    for (size_t a = 0; a < R.size() && dom < 0; a++) { bool all = true; for (size_t b = 0; b < R.size(); b++) if (a != b && !dominates(R[a], R[b])) { all = false; break; } if (all) dom = (int)a; }
    printf("K %d N %d candidates %zu dominant %s states %ld multi %ld |", K, n, R.size(), dom >= 0 ? "yes" : "NO", nstates, nmulti);
    for (size_t a = 0; a < R.size(); a++) { if (dom >= 0 && (int)a != dom) continue; for (auto x : R[a]) printf(" %llu", (unsigned long long)x); printf(" |"); }
    printf("\n"); fflush(stdout);
  }
  fprintf(stderr, "windows per r (canonical truncated landscapes reached for N <= %d):", N);
  for (int r = 0; r <= N; r++) fprintf(stderr, " %d:%zu", r, memo[r].size()); fprintf(stderr, "\n");
  return 0;
}
