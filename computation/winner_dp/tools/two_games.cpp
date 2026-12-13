// two_games.cpp -- structure of the optimal FIRST game when two games remain (r = 2), over all canonical states.
// Value of first game p: Phi(Z + A^p) + Phi(Z + B^p) (last-game lemma).
// H3a: some optimal first game involves a leader (max Z_x).
// H3b: some optimal first game is leader vs runner-up (top two Z, any tie-break).
// H3c: some optimal first game has both players among the top three Z (any tie-break).
// usage: two_games K Mmax threads
#include "../src/core.hpp"
#include <mutex>

template <int K>
int run(int Mmax) {
  constexpr int P = K * (K - 1) / 2;
  vector<vector<Key>> G(Mmax + 1);
  {
    int8_t z[P] = {0};
    Key k;
    encode<P>(z, k);
    G[0].push_back(k);
  }
  for (int m = 0; m < Mmax; m++) {
    vector<vector<Key>> loc(g_threads);
    atomic<size_t> next{0};
    vector<thread> th;
    for (int t = 0; t < g_threads; t++)
      th.emplace_back([&, t] {
        for (;;) {
          size_t i = next.fetch_add(1);
          if (i >= G[m].size()) break;
          int8_t d[P];
          decode<P>(G[m][i], d);
          Canon<K> c;
          for (int p = 0; p < P; p++) {
            int old = d[p];
            for (int sg = -1; sg <= 1; sg += 2) {
              if ((old > 0 && sg < 0) || (old < 0 && sg > 0)) continue;
              d[p] = (int8_t)(old + sg);
              c.run(d);
              Key k;
              c.key(k);
              loc[t].push_back(k);
            }
            d[p] = (int8_t)old;
          }
        }
      });
    for (auto& x : th) x.join();
    for (auto& l : loc) G[m + 1].insert(G[m + 1].end(), l.begin(), l.end());
    sort(G[m + 1].begin(), G[m + 1].end());
    G[m + 1].erase(unique(G[m + 1].begin(), G[m + 1].end()), G[m + 1].end());
  }
  for (int m = 0; m <= Mmax; m++) {
    atomic<size_t> va{0}, vb{0}, vc{0}, next{0};
    mutex mu;
    string exa, exb, exc;
    vector<thread> th;
    for (int t = 0; t < g_threads; t++)
      th.emplace_back([&] {
        for (;;) {
          size_t idx = next.fetch_add(1);
          if (idx >= G[m].size()) break;
          int8_t d[P];
          decode<P>(G[m][idx], d);
          u64 Z[K], AP[P][K];
          statsOf<K, u64>(d, Z, AP);
          u64 vals[P], best = 0;
          for (int p = 0; p < P; p++) {
            u64 v1[K], v2[K];
            for (int x = 0; x < K; x++) { v1[x] = Z[x] + AP[p][x]; v2[x] = 2 * Z[x] - AP[p][x]; }
            vals[p] = Phi<K, u64>(v1) + Phi<K, u64>(v2);
            best = max(best, vals[p]);
          }
          // rank thresholds: z1 >= z2 >= z3 (multiset)
          u64 s[K];
          memcpy(s, Z, sizeof s);
          sort(s, s + K, greater<u64>());
          u64 z1 = s[0], z2 = K > 1 ? s[1] : 0, z3 = K > 2 ? s[2] : 0;
          bool a = false, b = false, c = false;
          for (int j = 1; j < K; j++)
            for (int i = 0; i < j; i++) {
              if (vals[pidx(i, j)] != best) continue;
              u64 hi = max(Z[i], Z[j]), lo = min(Z[i], Z[j]);
              if (hi == z1) a = true;
              if (hi == z1 && lo >= z2) b = true;  // lo >= z2 and hi == z1: a top-two pair (ties allowed)
              if (hi >= z2 && lo >= z3) c = true;  // both within the top three values
            }
          auto show = [&]() {
            string r = "d=[";
            for (int p = 0; p < P; p++) r += (p ? "," : "") + to_string(d[p]);
            return r + "]";
          };
          if (!a) { va++; lock_guard<mutex> g(mu); if (exa.empty()) exa = show(); }
          if (!b) { vb++; lock_guard<mutex> g(mu); if (exb.empty()) exb = show(); }
          if (!c) { vc++; lock_guard<mutex> g(mu); if (exc.empty()) exc = show(); }
        }
      });
    for (auto& x : th) x.join();
    printf("K=%d M=%d states=%zu H3a_viol=%zu %s H3b_viol=%zu %s H3c_viol=%zu %s\n", K, m, G[m].size(), va.load(),
           exa.c_str(), vb.load(), exb.c_str(), vc.load(), exc.c_str());
    fflush(stdout);
  }
  return 0;
}

int main(int argc, char** argv) {
  int K = atoi(argv[1]), M = atoi(argv[2]);
  g_threads = atoi(argv[3]);
  switch (K) {
    case 3: return run<3>(M);
    case 4: return run<4>(M);
    case 5: return run<5>(M);
    case 6: return run<6>(M);
    case 7: return run<7>(M);
  }
  return 1;
}
