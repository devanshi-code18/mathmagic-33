// Referee's long-double DP for T3's R (adjacent min-margin) and W (forest) policies.
// Truth = identity (0 best). R: uniform over K! starting orders (= uniform prior by label equivariance).
// W: uniform random tie-breaking and uniform random root output (equivariant) -> same error for every truth.
// Pruning (rigorous bracket): a state s is dropped when mass(s)*B(s) < thr, where B(s) bounds P(error at N | s):
//   R: B = min(1, sum over adjacent pairs of (q/p)^margin) if pi correct, else 1
//      (an error needs a future swap; the first one needs a current adjacent record to fall by its margin;
//       each pair's record, observed at its own play times, is a p-biased walk -> ruin prob (q/p)^margin)
//   W: B = 1.
// Reported 'dropped' = sum of mass*B over dropped states: true error in [computed, computed + dropped].
#include <bits/stdc++.h>
using namespace std;
typedef long double LD;
struct Key { uint64_t a, b; bool operator==(const Key&o) const { return a==o.a && b==o.b; } };
struct KH { size_t operator()(const Key&k) const { uint64_t h = k.a*0x9E3779B97F4A7C15ULL ^ (k.b + 0x632BE59BD9B4E019ULL + (k.a<<6) + (k.a>>2)); h ^= h>>31; h *= 0xBF58476D1CE4E5B9ULL; h ^= h>>29; return h; } };

int K, L; LD p, q;
int pidx[8][8];

struct RS { int pi[8]; int x[28]; };
Key rencode(const RS&s) {
  __uint128_t v = 0; int sh = 0;
  for (int i = 0; i < K; i++) { v |= (__uint128_t)s.pi[i] << sh; sh += 3; }
  for (int e = 0; e < L; e++) { v |= (__uint128_t)(s.x[e] + 512) << sh; sh += 10; }
  return Key{(uint64_t)v, (uint64_t)(v >> 64)};
}
RS rdecode(const Key&k) {
  __uint128_t v = ((__uint128_t)k.b << 64) | k.a; RS s; int sh = 0;
  for (int i = 0; i < K; i++) { s.pi[i] = (int)((v >> sh) & 7); sh += 3; }
  for (int e = 0; e < L; e++) { s.x[e] = (int)((v >> sh) & 1023) - 512; sh += 10; }
  return s;
}
struct WS { int par[8]; int w[8]; };
Key wencode(const WS&s) {
  __uint128_t v = 0; int sh = 0;
  for (int i = 0; i < K; i++) { v |= (__uint128_t)(s.par[i] < 0 ? 15 : s.par[i]) << sh; sh += 4; v |= (__uint128_t)s.w[i] << sh; sh += 12; }
  return Key{(uint64_t)v, (uint64_t)(v >> 64)};
}
WS wdecode(const Key&k) {
  __uint128_t v = ((__uint128_t)k.b << 64) | k.a; WS s; int sh = 0;
  for (int i = 0; i < K; i++) { int pp = (int)((v >> sh) & 15); s.par[i] = pp == 15 ? -1 : pp; sh += 4; s.w[i] = (int)((v >> sh) & 4095); sh += 12; }
  return s;
}

int main(int argc, char** argv) {
  if (argc < 7) { fprintf(stderr, "usage: dp R|W K pnum pden Nmax thr [tie left|right] [every]\n"); return 1; }
  char which = argv[1][0]; K = atoi(argv[2]); long pn = atol(argv[3]), pd = atol(argv[4]);
  int Nmax = atoi(argv[5]); LD thr = strtold(argv[6], 0); string tie = argc > 7 ? argv[7] : "left";
  int every = argc > 8 ? atoi(argv[8]) : 1;
  p = (LD)pn / pd; q = 1 - p; L = K*(K-1)/2; LD rho = q / p;
  { int e = 0; for (int i = 0; i < K; i++) for (int j = i+1; j < K; j++) { pidx[i][j] = pidx[j][i] = e++; } }
  LD a = 1.0L / K; LD F = powl(p, 1-a)*powl(q, a) + powl(q, 1-a)*powl(p, a); LD C = -logl(F);
  vector<LD> rpow(1100); rpow[0] = 1; for (int i = 1; i < 1100; i++) rpow[i] = rpow[i-1]*rho;
  unordered_map<Key, LD, KH> cur, nxt; cur.reserve(1 << 22); nxt.reserve(1 << 22);
  LD dropped = 0;
  if (which == 'R') {
    vector<int> perm(K); iota(perm.begin(), perm.end(), 0); int nst = 0;
    do { RS s; for (int i = 0; i < K; i++) s.pi[i] = perm[i]; for (int e = 0; e < L; e++) s.x[e] = 0; cur[rencode(s)] += 1; nst++; } while (next_permutation(perm.begin(), perm.end()));
    for (auto& kv : cur) kv.second /= nst;
  } else {
    WS s; for (int i = 0; i < K; i++) { s.par[i] = -1; s.w[i] = 0; } cur[wencode(s)] = 1;
  }
  printf("# which=%c K=%d p=%ld/%ld C=%.12Lf thr=%Lg tie=%s\n", which, K, pn, pd, C, thr, tie.c_str());
  printf("# N nstates errR errW log(errR)+NC log(errW)+NC dropped_errbound\n");
  for (int N = 0; N <= Nmax; N++) {
    LD eR = 0, eW = 0;
    for (auto& kv : cur) {
      LD v = kv.second;
      if (which == 'R') {
        RS s = rdecode(kv.first); bool id = true; for (int i = 0; i < K; i++) if (s.pi[i] != i) id = false;
        if (!id) eR += v; if (s.pi[0] != 0) eW += v;
      } else {
        WS s = wdecode(kv.first); int nr = 0; bool zr = false; for (int i = 0; i < K; i++) if (s.par[i] < 0) { nr++; if (i == 0) zr = true; }
        eW += v * (1 - (zr ? 1.0L/nr : 0.0L)); eR = NAN;
      }
    }
    if (N % every == 0 || N == Nmax)
      printf("%d %zu %.15Le %.15Le %.9Lf %.9Lf %.3Le\n", N, cur.size(), eR, eW, logl(eR)+N*C, logl(eW)+N*C, dropped);
    fflush(stdout);
    if (N == Nmax) break;
    nxt.clear();
    for (auto& kv : cur) {
      LD v = kv.second;
      if (which == 'R') {
        RS s = rdecode(kv.first);
        int bk = -1, bm = INT_MAX; bool id = true; LD B = 0;
        for (int i = 0; i < K; i++) if (s.pi[i] != i) id = false;
        for (int k = 0; k + 1 < K; k++) {
          int A = s.pi[k], Bp = s.pi[k+1]; int e = pidx[A][Bp];
          int mg = A < Bp ? s.x[e] : -s.x[e];
          if (mg < 0) { fprintf(stderr, "invariant broken\n"); return 2; }
          B += rpow[min(mg, 1099)];
          if (mg < bm || (tie == "right" && mg == bm)) { bm = mg; bk = k; }
        }
        if (!id || B > 1) B = 1;
        if (v * B < thr) { dropped += v * B; continue; }
        int A = s.pi[bk], Bq = s.pi[bk+1]; int e = pidx[A][Bq];
        for (int o = 0; o < 2; o++) {
          RS t = s; t.x[e] += (o == 0 ? 1 : -1);
          int winner = (o == 0) ? min(A, Bq) : max(A, Bq);
          if (bm == 0 && winner == Bq) swap(t.pi[bk], t.pi[bk+1]);
          if (abs(t.x[e]) > 500) { fprintf(stderr, "overflow\n"); return 3; }
          nxt[rencode(t)] += v * (o == 0 ? p : q);
        }
      } else {
        if (v < thr) { dropped += v; continue; }
        WS s = wdecode(kv.first);
        int ne = 0; for (int i = 0; i < K; i++) if (s.par[i] >= 0) ne++;
        vector<pair<int,int>> opts;
        if (ne < K-1) {
          vector<int> R; for (int i = 0; i < K; i++) if (s.par[i] < 0) R.push_back(i);
          for (size_t i = 0; i < R.size(); i++) for (size_t j = i+1; j < R.size(); j++) opts.push_back({R[i], R[j]});
        } else {
          int mw = INT_MAX; for (int i = 0; i < K; i++) if (s.par[i] >= 0) mw = min(mw, s.w[i]);
          for (int i = 0; i < K; i++) if (s.par[i] >= 0 && s.w[i] == mw) opts.push_back({s.par[i], i});
        }
        LD share = v / opts.size();
        for (auto& op : opts) {
          int u = op.first, c = op.second; int bt = min(u, c), wr = max(u, c);
          for (int o = 0; o < 2; o++) {
            int winner = o == 0 ? bt : wr; WS t = s;
            if (ne < K-1) { int loser = winner == u ? c : u; t.par[loser] = winner; t.w[loser] = 1; }
            else { if (winner == u) t.w[c]++; else { t.w[c]--; if (t.w[c] == 0) t.par[c] = -1; } }
            if (t.w[c] > 4000) { fprintf(stderr, "overflow\n"); return 3; }
            nxt[wencode(t)] += share * (o == 0 ? p : q);
          }
        }
      }
    }
    swap(cur, nxt);
  }
  return 0;
}
