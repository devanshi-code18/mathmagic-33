// LE adjacent min-margin ranking rule, K players, forward DP with pruning (truth = identity, start pi = identity).
// Rule: play the adjacent pair (pi[k], pi[k+1]) with the smallest net record of pi[k] over pi[k+1]
// (first k on ties); if that record is 0 and pi[k+1] wins, swap them.
// Error at time n = P(pi_n != identity). Prints n, err, err*exp(C_{1/K} n), #states, pruned mass.
// Usage: ./le_mm K p Nmax prune every
#include <bits/stdc++.h>
#include <parallel/algorithm>
using namespace std;
typedef unsigned __int128 u64;
int K, NP; int pidx[8][8];
static const int RB = 9; static const int OFF = 255;
struct St { u64 key; double w; };
// key layout: perm (K*3 bits) | records NP*RB bits
static inline u64 pack(const int* pi, const int* d) {
  u64 k = 0;
  for (int i = 0; i < K; i++) k = (k << 3) | (u64)pi[i];
  for (int e = 0; e < NP; e++) k = (k << RB) | (u64)(d[e] + OFF);
  return k;
}
static inline void unpack(u64 k, int* pi, int* d) {
  for (int e = NP - 1; e >= 0; e--) { d[e] = (int)(k & ((1u << RB) - 1)) - OFF; k >>= RB; }
  for (int i = K - 1; i >= 0; i--) { pi[i] = (int)(k & 7); k >>= 3; }
}
int main(int argc, char** argv) {
  K = atoi(argv[1]); double p = atof(argv[2]); int Nmax = atoi(argv[3]); double prune = atof(argv[4]); int every = atoi(argv[5]);
  double q = 1 - p, a = 1.0 / K;
  double C = -log(pow(p, 1 - a) * pow(q, a) + pow(q, 1 - a) * pow(p, a));
  NP = 0; for (int i = 0; i < K; i++) for (int j = i + 1; j < K; j++) { pidx[i][j] = NP; pidx[j][i] = NP; NP++; }
  if (K * 3 + NP * RB > 128) { fprintf(stderr, "too wide\n"); return 1; }
  vector<St> cur, nxt;
  { int pi[8], d[28]; for (int i = 0; i < K; i++) pi[i] = (argc > 6) ? (argv[6][i] - '0') : i; for (int e = 0; e < NP; e++) d[e] = 0; cur.push_back({pack(pi, d), 1.0}); }
  double pruned = 0;
  for (int n = 1; n <= Nmax; n++) {
    size_t S = cur.size();
    nxt.resize(2 * S);
    double prl = 0;
    #pragma omp parallel for reduction(+:prl) schedule(static)
    for (size_t i = 0; i < S; i++) {
      int pi[8], d[28]; unpack(cur[i].key, pi, d);
      int bk = 0, best = INT_MAX;
      for (int k = 0; k < K - 1; k++) {
        int x = pi[k], y = pi[k + 1];
        int rec = (x < y) ? d[pidx[x][y]] : -d[pidx[x][y]];
        if (rec < best) { best = rec; bk = k; }
      }
      int x = pi[bk], y = pi[bk + 1], e = pidx[x][y];
      for (int o = 0; o < 2; o++) {
        // o=1: truth wins (smaller index wins) prob p
        double pr = o ? p : q;
        int win = o ? min(x, y) : max(x, y);
        int dd[28]; memcpy(dd, d, sizeof(int) * NP);
        dd[e] += (win == min(x, y)) ? 1 : -1;
        int pp[8]; memcpy(pp, pi, sizeof(int) * K);
        if (best == 0 && win == y) { pp[bk] = y; pp[bk + 1] = x; }
        double w = cur[i].w * pr;
        if (w < prune || abs(dd[e]) > OFF) { prl += w; nxt[2 * i + o] = {(~(u64)0), 0.0}; }
        else nxt[2 * i + o] = {pack(pp, dd), w};
      }
    }
    pruned += prl;
    __gnu_parallel::sort(nxt.begin(), nxt.end(), [](const St& A, const St& B) { return A.key < B.key; });
    cur.clear();
    for (size_t i = 0; i < nxt.size(); i++) {
      if (nxt[i].key == (~(u64)0)) break;
      if (!cur.empty() && cur.back().key == nxt[i].key) cur.back().w += nxt[i].w;
      else cur.push_back(nxt[i]);
    }
    if (n % every == 0 || n == Nmax) {
      double err = 0;
      #pragma omp parallel for reduction(+:err)
      for (size_t i = 0; i < cur.size(); i++) {
        u64 k = cur[i].key >> (NP * RB); bool id = true;
        for (int j = K - 1; j >= 0; j--) { if ((int)(k & 7) != j) id = false; k >>= 3; }
        if (!id) err += cur[i].w;
      }
      printf("%d %.10e %.8f %zu %.3e\n", n, err, err * exp(C * n), cur.size(), pruned);
      fflush(stdout);
    }
  }
}
