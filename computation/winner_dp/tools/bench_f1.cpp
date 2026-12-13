// micro-benchmark: F1fast vs F1naive agreement and timing on random states
#include "../src/core.hpp"
#include <array>
template <int K>
void bench(int M) {
  constexpr int P = K * (K - 1) / 2;
  u64 rng = 7;
  vector<array<int8_t, P>> ds(20000);
  for (auto& a : ds) {
    a.fill(0);
    int m = 0;
    while (m < M) {
      rng = smix(rng);
      int p = rng % P;
      int sg = (rng >> 32) & 1 ? 1 : -1;
      if (a[p] * sg < 0) continue;
      a[p] += sg;
      m++;
    }
  }
  double t0 = now_s();
  u64 acc = 0;
  for (auto& a : ds) acc += F1fast<K, u64>(a.data());
  double t1 = now_s();
  for (auto& a : ds) { Canon<K> c; c.run(a.data()); acc += c.best[0]; }
  double t2 = now_s();
  int bad = 0;
  for (int q = 0; q < 300; q++) bad += F1fast<K, u64>(ds[q].data()) != F1naive<K, u64>(ds[q].data());
  printf("K=%d M=%d F1fast %.2f us canon %.2f us bad=%d (%llu)\n", K, M, (t1 - t0) / ds.size() * 1e6,
         (t2 - t1) / ds.size() * 1e6, bad, (unsigned long long)acc);
}
int main() { bench<6>(15); bench<7>(13); bench<8>(13); bench<8>(15); }
