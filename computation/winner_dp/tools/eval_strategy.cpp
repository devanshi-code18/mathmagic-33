// eval_strategy.cpp -- independent replay of a strategy file (same format as tools/eval_strategy.py), for large K.
// For every true order of the K players (K! of them), propagates exact path weights (2 if the better player wins
// the game, 1 otherwise) through the policy DAG and adds the weight of every leaf whose guess is the best player.
// Value = total / (K! 3^N).  No DP, reduction or symmetry.  usage: eval_strategy FILE threads
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
#include <fstream>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;

static string s128(u128 v) {
  if (!v) return "0";
  string s;
  while (v) { s += char('0' + (int)(v % 10)); v /= 10; }
  reverse(s.begin(), s.end());
  return s;
}
static u128 g128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: eval_strategy FILE threads\n"); return 1; }
  int T = atoi(argv[2]);
  ifstream in(argv[1]);
  string line, claimed;
  int K = -1, N = -1;
  struct Raw { char kind; int n; vector<int> d; int a, b; };
  vector<Raw> raw;
  while (getline(in, line)) {
    if (line.empty() || line[0] == '#') continue;
    istringstream ss(line);
    string tag;
    ss >> tag;
    if (tag == "K") ss >> K;
    else if (tag == "N") ss >> N;
    else if (tag == "value") ss >> claimed;
    else if (tag == "G" || tag == "L") {
      Raw r;
      r.kind = tag[0];
      ss >> r.n;
      int P = K * (K - 1) / 2;
      r.d.resize(P);
      for (int q = 0; q < P; q++) ss >> r.d[q];
      ss >> r.a;
      if (r.kind == 'G') ss >> r.b; else r.b = -1;
      raw.push_back(r);
    }
  }
  int P = K * (K - 1) / 2;
  // pair index in lexicographic (i,j) order, as in the file
  vector<vector<int>> lexIdx(K, vector<int>(K, -1));
  for (int i = 0, q = 0; i < K; i++)
    for (int j = i + 1; j < K; j++) lexIdx[i][j] = q++;
  map<pair<int, vector<int>>, int> id;
  for (size_t t = 0; t < raw.size(); t++) id[{raw[t].n, raw[t].d}] = (int)t;
  int M = (int)raw.size();
  vector<int> wc(M, -1), lc(M, -1), pi(M), pj(M), guess(M, -1), order(M);
  for (int t = 0; t < M; t++) {
    order[t] = t;
    if (raw[t].kind == 'L') { guess[t] = raw[t].a; continue; }
    int i = raw[t].a, j = raw[t].b, q = lexIdx[i][j];
    pi[t] = i; pj[t] = j;
    vector<int> dw = raw[t].d, dl = raw[t].d;
    dw[q]++; dl[q]--;
    auto a = id.find({raw[t].n + 1, dw}), b = id.find({raw[t].n + 1, dl});
    if (a == id.end() || b == id.end()) { fprintf(stderr, "policy undefined at a reachable state\n"); return 2; }
    wc[t] = a->second; lc[t] = b->second;
  }
  sort(order.begin(), order.end(), [&](int x, int y) { return raw[x].n < raw[y].n; });
  int root = id.at({0, vector<int>(P, 0)});
  if (raw[order[0]].n != 0 || order[0] != root) {}
  // enumerate permutations in T chunks
  u64 fact = 1;
  for (int i = 2; i <= K; i++) fact *= i;
  vector<u128> part(T, 0);
  vector<thread> th;
  for (int t = 0; t < T; t++)
    th.emplace_back([&, t] {
      u64 lo = fact * t / T, hi = fact * (t + 1) / T;
      if (lo >= hi) return;
      // unrank lo (lexicographic)
      vector<int> perm, pool;
      for (int i = 0; i < K; i++) pool.push_back(i);
      u64 r = lo;
      for (int i = K; i >= 1; i--) {
        u64 f = 1;
        for (int q = 2; q < i; q++) f *= q;
        int k = (int)(r / f);
        r %= f;
        perm.push_back(pool[k]);
        pool.erase(pool.begin() + k);
      }
      vector<u64> w(M);
      vector<int> rank(K);
      u128 acc = 0;
      for (u64 c = lo; c < hi; c++) {
        for (int pos = 0; pos < K; pos++) rank[perm[pos]] = pos;  // perm[0] is the best player
        fill(w.begin(), w.end(), 0);
        w[root] = 1;
        for (int x : order) {
          u64 v = w[x];
          if (!v) continue;
          if (guess[x] >= 0) { if (guess[x] == perm[0]) acc += v; continue; }
          bool ib = rank[pi[x]] < rank[pj[x]];
          w[wc[x]] += v * (ib ? 2 : 1);
          w[lc[x]] += v * (ib ? 1 : 2);
        }
        next_permutation(perm.begin(), perm.end());
      }
      part[t] = acc;
    });
  for (auto& x : th) x.join();
  u128 tot = 0;
  for (auto v : part) tot += v;
  u128 den = fact;
  for (int i = 0; i < N; i++) den *= 3;
  u128 g = g128(tot, den);
  string val = s128(tot / g) + "/" + s128(den / g);
  printf("%s\tK=%d\tN=%d\treplayed=%s\tclaimed=%s\t%s\n", argv[1], K, N, val.c_str(), claimed.c_str(),
         val == claimed ? "OK" : "MISMATCH");
  return val == claimed ? 0 : 1;
}
