// self-test: F1closed == F1naive, F2fast == F2naive on random states; timings
#include "../src/core.hpp"
#include <array>
template <int K>
int test(int M, int trials) {
  constexpr int P = K * (K - 1) / 2;
  u64 rng = 99 + K * 131 + M;
  int bad1 = 0, bad2 = 0;
  for (int t = 0; t < trials; t++) {
    int8_t d[P] = {0};
    int m = 0;
    while (m < M) {
      rng = smix(rng);
      int p = rng % P;
      int sg = (rng >> 32) & 1 ? 1 : -1;
      if (d[p] * sg < 0) continue;
      d[p] += sg;
      m++;
    }
    bad1 += F1closed<K, u64>(d) != F1naive<K, u64>(d);
    bad1 += F1fast<K, u64>(d) != F1naive<K, u64>(d);
    if (t < trials / 4) bad2 += F2fast<K, u64>(d) != F2naive<K, u64>(d);
    bad2 += F3fast<K, u64>(d) != F3naive<K, u64>(d);
  }
  printf("K=%d M=%d trials=%d F1 mismatches=%d F2/F3 mismatches=%d\n", K, M, trials, bad1, bad2);
  return bad1 + bad2;
}
template <int K>
void timing(int M) {
  constexpr int P = K * (K - 1) / 2;
  u64 rng = 7;
  vector<array<int8_t, P>> ds(20000);
  for (auto& a : ds) {
    a.fill(0);
    int m = 0;
    while (m < M) { rng = smix(rng); int p = rng % P; int sg = (rng >> 32) & 1 ? 1 : -1; if (a[p] * sg < 0) continue; a[p] += sg; m++; }
  }
  u64 acc = 0;
  double t0 = now_s();
  for (auto& a : ds) acc += F1closed<K, u64>(a.data());
  double t1 = now_s();
  for (auto& a : ds) acc += F2fast<K, u64>(a.data());
  double t2 = now_s();
  for (size_t q = 0; q < ds.size() / 20; q++) acc += F3fast<K, u64>(ds[q].data());
  double t3 = now_s();
  printf("K=%d M=%d F3fast %.2f us\n", K, M, (t3 - t2) / (ds.size() / 20) * 1e6);
  printf("K=%d M=%d F1closed %.2f us F2fast %.2f us (%llu)\n", K, M, (t1 - t0) / ds.size() * 1e6, (t2 - t1) / ds.size() * 1e6, (unsigned long long)acc);
}
int main() {
  int bad = 0;
  for (int M : {0, 1, 2, 3, 5, 8, 11, 14}) { bad += test<3>(M, 400); bad += test<4>(M, 400); bad += test<5>(M, 400); bad += test<6>(M, 200); }
  for (int M : {0, 1, 4, 9, 13}) { bad += test<7>(M, 80); bad += test<8>(M, 40); }
  for (int M : {0, 3, 8, 12}) bad += test<9>(M, 8);
  timing<6>(15); timing<7>(13); timing<8>(13); timing<8>(15); timing<9>(12);
  printf("TOTAL mismatches %d\n", bad);
  return bad != 0;
}
