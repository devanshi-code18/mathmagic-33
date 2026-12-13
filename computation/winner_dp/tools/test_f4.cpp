// self-test: F4fast == F4naive (children by F3fast) on random states; timing
#include "../src/core.hpp"
template <int K>
int test(int M, int trials) {
  constexpr int P = K * (K - 1) / 2;
  u64 rng = 1234 + K * 77 + M;
  int bad = 0;
  double tf = 0, tn = 0;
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
    double t0 = now_s();
    u64 a = F4fast<K, u64>(d);
    double t1 = now_s();
    u64 b = F4naive<K, u64>(d);
    double t2 = now_s();
    tf += t1 - t0; tn += t2 - t1;
    bad += a != b;
  }
  printf("K=%d M=%d trials=%d F4 mismatches=%d  F4fast %.0f us  F4naive %.0f us\n", K, M, trials, bad, tf / trials * 1e6, tn / trials * 1e6);
  return bad;
}
int main() {
  int bad = 0;
  for (int M : {0, 1, 2, 3, 5, 8, 12}) { bad += test<3>(M, 50); bad += test<4>(M, 30); bad += test<5>(M, 10); }
  for (int M : {0, 2, 7, 11}) { bad += test<6>(M, 4); bad += test<7>(M, 2); }
  for (int M : {0, 5, 13}) bad += test<8>(M, 1);
  printf("TOTAL mismatches %d\n", bad);
  return bad != 0;
}
