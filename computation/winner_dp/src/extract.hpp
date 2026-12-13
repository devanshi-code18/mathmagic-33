// extract.hpp -- deterministic optimal strategy extraction (DAG over (depth, labelled d)), shared by solvers.
// SolverT must provide: V childVal(const int8_t* d, int M(d), int r) const.
#pragma once
#include "core.hpp"

template <int K, class V, class SolverT>
static string extractStrategy(const SolverT& S, int N, const string& path, V expectF) {
  constexpr int P = K * (K - 1) / 2;
  auto pairOf = [](int p, int& i, int& j) {
    j = 1;
    while (j * (j + 1) / 2 <= p) j++;
    i = p - j * (j - 1) / 2;
  };
  vector<int> lp;
  for (int i = 0; i < K; i++)
    for (int j = i + 1; j < K; j++) lp.push_back(pidx(i, j));
  struct Node { vector<int8_t> d; int act = -1; V val = 0; vector<int> opt; };
  vector<map<Key, Node>> lev(N + 1);
  {
    Node z;
    z.d.assign(P, 0);
    Key k;
    encode<P>(z.d.data(), k);
    lev[0][k] = z;
  }
  for (int n = 0; n < N; n++) {
    int r = N - n;
    vector<Node*> nodes;
    for (auto& kv : lev[n]) nodes.push_back(&kv.second);
    parallel_for(nodes.size(), 1, [&](size_t q) {
      Node& nd = *nodes[q];
      int8_t d[P];
      memcpy(d, nd.d.data(), P);
      int M = 0;
      for (int p = 0; p < P; p++) M += abs(d[p]);
      V best = 0;
      vector<V> vals(P);
      for (int p = 0; p < P; p++) {
        int old = d[p];
        V s = 0;
        for (int sg = -1; sg <= 1; sg += 2) {
          d[p] = (int8_t)(old + sg);
          bool growp = abs(old + sg) > abs(old);
          V v = S.childVal(d, growp ? M + 1 : M - 1, r - 1);
          s += growp ? v : (V)(2 * v);
        }
        d[p] = (int8_t)old;
        vals[p] = s;
        if (s > best) best = s;
      }
      nd.val = best;
      for (int p : lp)
        if (vals[p] == best) nd.opt.push_back(p);
      nd.act = nd.opt[0];
    });
    for (Node* ndp : nodes) {
      Node& nd = *ndp;
      for (int sg = 1; sg >= -1; sg -= 2) {
        Node c;
        c.d = nd.d;
        c.d[nd.act] += sg;
        Key k;
        encode<P>(c.d.data(), k);
        if (!lev[n + 1].count(k)) lev[n + 1][k] = c;
      }
    }
  }
  for (auto& kv : lev[N]) {
    V Z[K];
    V b = leafZ<K, V>(kv.second.d.data(), Z);
    int x = 0;
    while (Z[x] != b) x++;
    kv.second.act = x;
    kv.second.val = b;
    for (int y = 0; y < K; y++)
      if (Z[y] == b) kv.second.opt.push_back(y);
  }
  for (int n = N - 1; n >= 0; n--) {
    for (auto& kv : lev[n]) {
      Node& nd = kv.second;
      V s = 0;
      for (int sg = 1; sg >= -1; sg -= 2) {
        vector<int8_t> cd = nd.d;
        cd[nd.act] += sg;
        Key k;
        encode<P>(cd.data(), k);
        bool growp = abs(cd[nd.act]) > abs(nd.d[nd.act]);
        V v = lev[n + 1].at(k).val;
        s += growp ? v : (V)(2 * v);
      }
      if (s != nd.val) { fprintf(stderr, "strategy value mismatch K=%d N=%d n=%d\n", K, N, n); abort(); }
    }
  }
  V got = lev[0].begin()->second.val;
  if (got != expectF) { fprintf(stderr, "root mismatch K=%d N=%d\n", K, N); abort(); }
  FILE* f = fopen(path.c_str(), "w");
  u128 den = 1;
  for (int i = 2; i <= K; i++) den *= i;
  for (int i = 0; i < N; i++) den *= 3;
  u128 g = gcd128((u128)got, den);
  fprintf(f, "# mm33 winner-objective strategy (deterministic, optimal)\n");
  fprintf(f, "# players 0..K-1; d lists d_ij = (#games i beat j) - (#games j beat i) for i<j in order");
  for (int p : lp) { int i, j; pairOf(p, i, j); fprintf(f, " %d%d", i, j); }
  fprintf(f, "\n# line 'G n d.. i j': after n games with net matrix d, play i vs j (i wins -> d_ij+1)\n");
  fprintf(f, "# line 'L N d.. x': after all N games, guess player x is the best\n");
  fprintf(f, "K %d\nN %d\nF %s\nvalue %s/%s\n", K, N, u128str((u128)got).c_str(), u128str((u128)got / g).c_str(),
          u128str(den / g).c_str());
  for (int n = 0; n <= N; n++)
    for (auto& kv : lev[n]) {
      const Node& nd = kv.second;
      fprintf(f, "%c %d", n < N ? 'G' : 'L', n);
      for (int p : lp) fprintf(f, " %d", nd.d[p]);
      if (n < N) { int i, j; pairOf(nd.act, i, j); fprintf(f, " %d %d\n", i, j); }
      else fprintf(f, " %d\n", nd.act);
    }
  fclose(f);
  string s;
  auto pairstr = [&](int p) { int i, j; pairOf(p, i, j); string t; t += char('A' + i); t += char('A' + j); return t; };
  for (int n = 1; n <= min(2, N - 1); n++)
    for (auto& kv : lev[n]) {
      const Node& nd = kv.second;
      s += "  depth " + to_string(n) + " d=[";
      for (size_t q = 0; q < lp.size(); q++) s += (q ? "," : "") + to_string(nd.d[lp[q]]);
      s += "] optimal:";
      for (int p : nd.opt) s += " " + pairstr(p);
      s += "\n";
    }
  return s;
}
