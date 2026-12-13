// wsolve.cpp -- exact DP for Math Magic #33, winner objective (W).
//
// State: net-result vector d (d_ij = #i beat j - #j beat i, i<j), M(d) = sum |d_ij|.
// F(d,0) = max_x sum_{orders s, top(s)=x} prod_{u above v in s} 2^{max(d_uv,0)}
// F(d,r) = max_{pairs p} [ c+ F(d+e_p,r-1) + c- F(d-e_p,r-1) ],
//          c = 1 if the move increases |d_p|, c = 2 if it decreases |d_p|.
// Then F(d,r) = sum over leaves of max_x sum_{top(s)=x} 2^{(r+M(d)+S_s(leaf))/2}, and
// P*(K,N) = F(0,N) / (K! 3^N).  All arithmetic is exact (unsigned integers).
//
// States are stored up to relabelling of players (canonical form by colour refinement +
// individualisation, lexicographic minimum over all leaves of the search tree).
// Layer G_m = canonical d with M(d) = m.  F(d,r) is stored for d in G_m, 1 <= r <= Nmax-m.
//
// usage: wsolve K Nmax threads outdir [Nstrat_lo Nstrat_hi]

#include "core.hpp"

template <class V>
struct Layer {
  Key* keys = nullptr;  // malloc'd, dense, sorted
  size_t nk = 0;
  vector<uint32_t> table;
  size_t cap = 0;
  int nr = 0;        // values stored for r = 1..nr
  vector<V> vals;    // vals[(r-1)*n + idx]
  ~Layer() { free(keys); }
  size_t n() const { return nk; }
  int64_t find(const Key& k) const {
    size_t i = frange(khash(k), cap);
    for (;;) {
      uint32_t t = table[i];
      if (!t) return -1;
      if (keys[t - 1] == k) return (int64_t)t - 1;
      if (++i == cap) i = 0;
    }
  }
  void buildIndex() {
    cap = nk + nk / 2 + 16;
    vector<uint32_t>(cap, 0).swap(table);
    atomic<uint32_t>* tb = reinterpret_cast<atomic<uint32_t>*>(table.data());
    parallel_for(nk, 1 << 14, [&](size_t idx) {
      size_t i = frange(khash(keys[idx]), cap);
      for (;;) {
        uint32_t exp = 0;
        if (tb[i].compare_exchange_strong(exp, (uint32_t)(idx + 1))) return;
        if (++i == cap) i = 0;
      }
    });
  }
};

struct Builder {
  size_t cap;
  Key* keys;
  atomic<uint8_t>* st;
  atomic<size_t> count{0};
  explicit Builder(size_t c) : cap(c) {
    keys = (Key*)malloc(sizeof(Key) * c);
    st = (atomic<uint8_t>*)calloc(c, 1);
    if (!keys || !st) { fprintf(stderr, "out of memory (builder cap %zu)\n", c); abort(); }
  }
  ~Builder() { free(keys); free(st); }
  void insert(const Key& k) {
    size_t i = frange(khash(k), cap);
    for (;;) {
      uint8_t s = st[i].load(memory_order_acquire);
      if (s == 0) {
        uint8_t exp = 0;
        if (st[i].compare_exchange_strong(exp, 1, memory_order_acq_rel)) {
          keys[i] = k;
          st[i].store(2, memory_order_release);
          count.fetch_add(1, memory_order_relaxed);
          return;
        }
        s = exp;
      }
      while (s == 1) { _mm_pause(); s = st[i].load(memory_order_acquire); }
      if (keys[i] == k) return;
      if (++i == cap) i = 0;
    }
  }
  // move occupied keys to the front, release the rest; returns the key array (caller frees)
  Key* compact(size_t& n) {
    size_t w = 0;
    for (size_t i = 0; i < cap; i++)
      if (st[i].load(memory_order_relaxed) == 2) keys[w++] = keys[i];
    free(st); st = nullptr;
    n = w;
    Key* out = (Key*)realloc(keys, sizeof(Key) * max<size_t>(w, 1));
    keys = nullptr;
    return out;
  }
};

template <int K, class V>
struct Solver {
  static constexpr int P = K * (K - 1) / 2;
  int Nmax = 0;
  int S = 0;  // layers G_0..G_{S-1} are stored
  vector<unique_ptr<Layer<V>>> G;

  static void pairOf(int p, int& i, int& j) {
    j = 1;
    while (j * (j + 1) / 2 <= p) j++;
    i = p - j * (j - 1) / 2;
  }

  // F(d, r) of a (not necessarily canonical) state d with M(d) = mc
  V childVal(const int8_t* d, int mc, int r) const {
    if (r == 0) return leafZ<K, V>(d, nullptr);
    if (mc >= S) {
      if (r != 1) { fprintf(stderr, "unstored layer m=%d r=%d\n", mc, r); abort(); }
      return F1fast<K, V>(d);
    }
    Canon<K> c;
    c.run(d);
    Key k;
    c.key(k);
    const Layer<V>& L = *G[mc];
    int64_t idx = L.find(k);
    if (idx < 0) { fprintf(stderr, "missing state m=%d r=%d\n", mc, r); abort(); }
    return L.vals[(size_t)(r - 1) * L.n() + idx];
  }

  void gen(int m) {  // G[m+1] from G[m]
    const Layer<V>& A = *G[m];
    size_t n = A.n();
    double grow = (m >= 1 && G[m - 1]->n() > 0) ? (double)n / G[m - 1]->n() : 32.0;
    size_t est = (size_t)(n * max(grow, 1.0)) + 4096;
    size_t cap = (size_t)(est / 0.7);
    for (;;) {
      auto b = make_unique<Builder>(cap);
      atomic<bool> abortf{false};
      size_t limit = (size_t)(cap * 0.92);
      parallel_for(n, 64, [&](size_t idx) {
        if (abortf.load(memory_order_relaxed)) return;
        int8_t d[P];
        decode<P>(A.keys[idx], d);
        Canon<K> c;
        for (int p = 0; p < P; p++) {
          int old = d[p];
          for (int sg = -1; sg <= 1; sg += 2) {
            if (old > 0 && sg < 0) continue;
            if (old < 0 && sg > 0) continue;
            d[p] = (int8_t)(old + sg);
            c.run(d);
            Key k;
            c.key(k);
            b->insert(k);
          }
          d[p] = (int8_t)old;
        }
        if (b->count.load(memory_order_relaxed) > limit) abortf.store(true);
      });
      if (abortf.load()) {
        fprintf(stderr, "  builder cap %zu too small, retrying\n", cap);
        cap = cap * 3 / 2;
        continue;
      }
      Layer<V>& B = *G[m + 1];
      B.keys = b->compact(B.nk);
      break;
    }
    Layer<V>& B = *G[m + 1];
    sort(B.keys, B.keys + B.nk);
    B.buildIndex();
  }

  void pass(int m, int r) {
    Layer<V>& A = *G[m];
    size_t n = A.n();
    V* out = A.vals.data() + (size_t)(r - 1) * n;
    if (r == 1) {
      parallel_for(n, 16, [&](size_t idx) {
        int8_t d[P];
        decode<P>(A.keys[idx], d);
        out[idx] = F1fast<K, V>(d);
      });
      return;
    }
    parallel_for(n, 4, [&](size_t idx) {
      int8_t d[P];
      decode<P>(A.keys[idx], d);
      V best = 0;
      for (int p = 0; p < P; p++) {
        int old = d[p];
        V s = 0;
        for (int sg = -1; sg <= 1; sg += 2) {
          d[p] = (int8_t)(old + sg);
          bool growp = abs(old + sg) > abs(old);
          V v = childVal(d, growp ? m + 1 : m - 1, r - 1);
          s += growp ? v : (V)(2 * v);
        }
        d[p] = (int8_t)old;
        if (s > best) best = s;
      }
      out[idx] = best;
    });
  }

  void solve(int nmax, bool skiplast) {
    Nmax = nmax;
    S = max(1, skiplast ? Nmax - 1 : Nmax);
    G.clear();
    for (int m = 0; m < S; m++) G.push_back(make_unique<Layer<V>>());
    {
      int8_t z[P] = {0};
      Layer<V>& L0 = *G[0];
      L0.keys = (Key*)malloc(sizeof(Key));
      encode<P>(z, L0.keys[0]);
      L0.nk = 1;
      L0.buildIndex();
    }
    for (int m = 0; m + 1 < S; m++) {
      double t0 = now_s();
      gen(m);
      fprintf(stderr, "K=%d gen G[%d]: %zu states (%.1fs, rss %zu MB)\n", K, m + 1, G[m + 1]->n(), now_s() - t0,
              rss_mb());
    }
    for (int m = 0; m < S; m++) {
      G[m]->nr = max(0, Nmax - m);
      G[m]->vals.assign((size_t)G[m]->nr * G[m]->n(), 0);
    }
    fprintf(stderr, "K=%d values allocated (rss %zu MB)\n", K, rss_mb());
    for (int r = 1; r <= Nmax; r++) {
      double t0 = now_s();
      size_t tot = 0;
      for (int m = 0; m <= Nmax - r && m < S; m++) { pass(m, r); tot += G[m]->n(); }
      fprintf(stderr, "K=%d r=%d: %zu states (%.1fs)\n", K, r, tot, now_s() - t0);
    }
  }

  V rootF(int N) const {
    if (N == 0) { int8_t z[P] = {0}; return leafZ<K, V>(z, nullptr); }
    return G[0]->vals[(size_t)(N - 1) * G[0]->n() + 0];
  }

  // lexicographic (i,j) order of pairs for output
  static vector<int> lexPairs() {
    vector<int> v;
    for (int i = 0; i < K; i++)
      for (int j = i + 1; j < K; j++) v.push_back(pidx(i, j));
    return v;
  }

  // Extract a deterministic optimal strategy for N as a DAG over (depth, labelled d).
  // Writes the strategy file and returns the opening summary.
  string extract(int N, const string& path, V expectF) {
    struct Node { vector<int8_t> d; int act = -1; V val = 0; vector<int> opt; };
    vector<map<Key, Node>> lev(N + 1);
    {
      Node z; z.d.assign(P, 0);
      Key k; encode<P>(z.d.data(), k);
      lev[0][k] = z;
    }
    vector<int> lp = lexPairs();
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
            V v = childVal(d, growp ? M + 1 : M - 1, r - 1);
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
          Node c; c.d = nd.d; c.d[nd.act] += sg;
          Key k; encode<P>(c.d.data(), k);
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
      for (int y = 0; y < K; y++) if (Z[y] == b) kv.second.opt.push_back(y);
    }
    // bottom-up value of the extracted strategy
    for (int n = N - 1; n >= 0; n--) {
      for (auto& kv : lev[n]) {
        Node& nd = kv.second;
        V s = 0;
        for (int sg = 1; sg >= -1; sg -= 2) {
          vector<int8_t> cd = nd.d; cd[nd.act] += sg;
          Key k; encode<P>(cd.data(), k);
          bool growp = abs(cd[nd.act]) > abs(nd.d[nd.act]);
          V v = lev[n + 1].at(k).val;
          s += growp ? v : (V)(2 * v);
        }
        if (s != nd.val) { fprintf(stderr, "strategy value mismatch K=%d N=%d n=%d\n", K, N, n); abort(); }
      }
    }
    V got = lev[0].begin()->second.val;
    if (got != expectF) { fprintf(stderr, "root mismatch K=%d N=%d\n", K, N); abort(); }
    // write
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
    size_t nnodes = 0;
    for (int n = 0; n <= N; n++)
      for (auto& kv : lev[n]) {
        const Node& nd = kv.second;
        nnodes++;
        fprintf(f, "%c %d", n < N ? 'G' : 'L', n);
        for (int p : lp) fprintf(f, " %d", nd.d[p]);
        if (n < N) { int i, j; pairOf(nd.act, i, j); fprintf(f, " %d %d\n", i, j); }
        else fprintf(f, " %d\n", nd.act);
      }
    fclose(f);
    // opening summary: optimal moves at the depth-1 node and the depth-2 nodes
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
    fprintf(stderr, "K=%d N=%d strategy: %zu nodes\n", K, N, nnodes);
    return s;
  }
};

template <int K, class V>
static int selftest(int M, int trials) {
  constexpr int P = K * (K - 1) / 2;
  u64 rng = 12345 + K * 1000 + M;
  int bad = 0;
  for (int t = 0; t < trials; t++) {
    int8_t d[P] = {0};
    int m = 0;
    while (m < M) {
      rng = smix(rng);
      int p = (int)(rng % P);
      int sg = (rng >> 32) & 1 ? 1 : -1;
      if (d[p] * sg < 0) continue;
      d[p] += sg;
      m++;
    }
    V a = F1fast<K, V>(d), b = F1naive<K, V>(d);
    if (a != b) bad++;
  }
  printf("selftest K=%d M=%d trials=%d mismatches=%d\n", K, M, trials, bad);
  return bad != 0;
}

template <int K, class V>
static int runK(int Nmax, const string& outdir, int slo, int shi, bool skiplast) {
  Solver<K, V> S;
  double t0 = now_s();
  S.solve(Nmax, skiplast);
  u128 fact = 1;
  for (int i = 2; i <= K; i++) fact *= i;
  string vpath = outdir + "/values_W_K" + to_string(K) + ".tsv";
  FILE* f = fopen(vpath.c_str(), "w");
  fprintf(f, "K\tN\tF\tnum\tden\tdecimal\n");
  for (int N = 0; N <= Nmax; N++) {
    u128 F = (u128)S.rootF(N);
    u128 den = fact;
    for (int i = 0; i < N; i++) den *= 3;
    u128 g = gcd128(F, den);
    u128 num = F / g, dd = den / g;
    char dec[64];  // 12 decimals, truncated (long division, no overflow)
    {
      u128 rem = F % den;
      int w = snprintf(dec, sizeof dec, "%d.", (int)(F / den));
      for (int q = 0; q < 12; q++) { rem *= 10; dec[w++] = char('0' + (int)(rem / den)); rem %= den; }
      dec[w] = 0;
    }
    fprintf(f, "%d\t%d\t%s\t%s\t%s\t%s\n", K, N, u128str(F).c_str(), u128str(num).c_str(), u128str(dd).c_str(), dec);
    printf("K=%d N=%d  %s/%s  %s\n", K, N, u128str(num).c_str(), u128str(dd).c_str(), dec);
    fflush(stdout);
  }
  fclose(f);
  fprintf(stderr, "K=%d Nmax=%d solved in %.1fs (rss %zu MB)\n", K, Nmax, now_s() - t0, rss_mb());
  if (slo <= shi) {
    string opath = outdir + "/openings_W_K" + to_string(K) + ".txt";
    FILE* fo = fopen(opath.c_str(), "w");
    for (int N = max(1, slo); N <= min(shi, Nmax); N++) {
      double t1 = now_s();
      string path = outdir + "/strategies/W_K" + to_string(K) + "_N" + to_string(N) + ".txt";
      string op = S.extract(N, path, S.rootF(N));
      fprintf(fo, "K=%d N=%d\n%s", K, N, op.c_str());
      fflush(fo);
      fprintf(stderr, "K=%d N=%d extracted (%.1fs)\n", K, N, now_s() - t1);
    }
    fclose(fo);
  }
  return 0;
}

template <int K>
static int dispatch(int Nmax, const string& outdir, int slo, int shi, bool skiplast, int test) {
  double lg = 0;
  for (int i = 2; i <= K; i++) lg += log2((double)i);
  lg += Nmax * log2(3.0);
  if (test) return lg < 62.0 ? selftest<K, u64>(Nmax, test) : selftest<K, u128>(Nmax, test);
  if (lg < 62.0) return runK<K, u64>(Nmax, outdir, slo, shi, skiplast);
  return runK<K, u128>(Nmax, outdir, slo, shi, skiplast);
}

int main(int argc, char** argv) {
  if (argc < 5) {
    fprintf(stderr,
            "usage: wsolve K Nmax threads outdir [Nstrat_lo Nstrat_hi [skiplast]]\n"
            "       wsolve K M threads test TRIALS   (F1fast vs naive on random states with M(d)=M)\n");
    return 1;
  }
  int K = atoi(argv[1]), Nmax = atoi(argv[2]);
  g_threads = atoi(argv[3]);
  string outdir = argv[4];
  int test = 0;
  if (outdir == "test") test = argc >= 6 ? atoi(argv[5]) : 1000;
  int slo = 1, shi = 0;
  bool skiplast = false;
  if (!test && argc >= 7) { slo = atoi(argv[5]); shi = atoi(argv[6]); }
  if (!test && argc >= 8) skiplast = atoi(argv[7]) != 0;
  int P = K * (K - 1) / 2;
  if (P + 2 * Nmax > 128) { fprintf(stderr, "key too small for K=%d Nmax=%d\n", K, Nmax); return 1; }
  if (Nmax > 120) return 1;
  if (!test && system(("mkdir -p " + outdir + "/strategies").c_str()) != 0) return 1;
  switch (K) {
    case 2: return dispatch<2>(Nmax, outdir, slo, shi, skiplast, test);
    case 3: return dispatch<3>(Nmax, outdir, slo, shi, skiplast, test);
    case 4: return dispatch<4>(Nmax, outdir, slo, shi, skiplast, test);
    case 5: return dispatch<5>(Nmax, outdir, slo, shi, skiplast, test);
    case 6: return dispatch<6>(Nmax, outdir, slo, shi, skiplast, test);
    case 7: return dispatch<7>(Nmax, outdir, slo, shi, skiplast, test);
    case 8: return dispatch<8>(Nmax, outdir, slo, shi, skiplast, test);
    case 9: return dispatch<9>(Nmax, outdir, slo, shi, skiplast, test);
  }
  return 1;
}
