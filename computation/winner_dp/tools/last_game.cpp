// last_game.cpp -- check structural hypotheses about the optimal LAST game (r = 1) over all canonical states.
// H1: some optimal last game is between the two current leaders (two largest Z_x; any tie-break).
// H2: every optimal last game involves a current leader (a player with maximal Z_x).
// usage: last_game K Mmax threads
#include "../src/core.hpp"
#include <mutex>

template <int K>
int run(int Mmax) {
  constexpr int P = K * (K - 1) / 2;
  // enumerate canonical states layer by layer (simple hash set per layer)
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
    atomic<size_t> v1{0}, v2{0}, next{0};
    mutex mu;
    string ex1, ex2;
    vector<thread> th;
    for (int t = 0; t < g_threads; t++)
      th.emplace_back([&] {
        for (;;) {
          size_t i = next.fetch_add(1);
          if (i >= G[m].size()) break;
          int8_t d[P];
          decode<P>(G[m][i], d);
          u64 Z[K];
          leafZ<K, u64>(d, Z);
          u64 zmax = 0;
          for (int x = 0; x < K; x++) zmax = max(zmax, Z[x]);
          // second largest value among the rest (multiset)
          u64 vals[P];
          u64 best = 0;
          for (int p = 0; p < P; p++) {
            int old = d[p];
            u64 s = 0;
            for (int sg = -1; sg <= 1; sg += 2) {
              d[p] = (int8_t)(old + sg);
              u64 v = leafZ<K, u64>(d, nullptr);
              s += abs(old + sg) > abs(old) ? v : 2 * v;
            }
            d[p] = (int8_t)old;
            vals[p] = s;
            best = max(best, s);
          }
          // H1: exists optimal pair {x,y} with Z_x = zmax and Z_y = max over others
          bool h1 = false, h2 = true;
          for (int j = 1; j < K; j++)
            for (int i0 = 0; i0 < j; i0++) {
              int p = pidx(i0, j);
              bool lead = Z[i0] == zmax || Z[j] == zmax;
              if (vals[p] == best && !lead) h2 = false;
              if (vals[p] == best) {
                // is {i0,j} a top-2 pair?
                u64 a = max(Z[i0], Z[j]), b = min(Z[i0], Z[j]);
                if (a == zmax) {
                  int cntAbove = 0;  // players other than i0,j with Z > b
                  for (int x = 0; x < K; x++)
                    if (x != i0 && x != j && Z[x] > b) cntAbove++;
                  if (cntAbove == 0) h1 = true;
                }
              }
            }
          auto show = [&]() {
            string s = "d=[";
            for (int p = 0; p < P; p++) s += (p ? "," : "") + to_string(d[p]);
            return s + "]";
          };
          if (!h1) { v1++; lock_guard<mutex> g(mu); if (ex1.empty()) ex1 = show(); }
          if (!h2) { v2++; lock_guard<mutex> g(mu); if (ex2.empty()) ex2 = show(); }
        }
      });
    for (auto& x : th) x.join();
    printf("K=%d M=%d states=%zu H1_violations=%zu %s H2_violations=%zu %s\n", K, m, G[m].size(), v1.load(),
           ex1.c_str(), v2.load(), ex2.c_str());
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
