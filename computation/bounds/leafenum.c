// Enumerate canonical leaf classes at depth N (all reachable d), output distinct (val, h[0..N]) rows.
// h[u] = number of orders with exactly u upsets (u_s = (N - S_s)/2); val = R or W leaf numerator.
#define main mm_main
#include "mm.c"
#undef main
typedef struct { uint8_t k[46]; } SK;
static uint8_t *SET; static u64 SCAP, SCNT;  // simple hash set of canonical keys (NP bytes)
static int ins(uint8_t *T, u64 cap, const uint8_t *k) {
  u64 h = 1469598103934665603ULL; for (int i = 0; i < NP; i++) { h ^= k[i]; h *= 1099511628211ULL; } h ^= h >> 31;
  u64 i = h & (cap - 1);
  for (;;) { uint8_t *s = T + i * (NP + 1); if (!s[0]) { s[0] = 1; memcpy(s + 1, k, NP); return 1; } if (!memcmp(s + 1, k, NP)) return 0; i = (i + 1) & (cap - 1); }
}
int main(int argc, char **argv) {
  KIND = argv[1][0] == 'W'; K = atoi(argv[2]); N = atoi(argv[3]);
  u64 cap = 1ULL << atoi(argv[4]);   // log2 capacity per level
  init_pairs(); init_binom();
  int RW = NP + 1;
  uint8_t *cur = calloc(cap, RW), *nxt = calloc(cap, RW);
  uint8_t z[45] = {0}; ins(cur, cap, z); u64 ncur = 1;
  for (int t = 0; t < N; t++) {
    memset(nxt, 0, cap * RW); u64 nn = 0;
    for (u64 i = 0; i < cap; i++) {
      uint8_t *s = cur + i * RW; if (!s[0]) continue;
      int8_t d[45]; memcpy(d, s + 1, NP);
      for (int p = 0; p < NP; p++) for (int sg = -1; sg <= 1; sg += 2) {
        d[p] += sg; uint8_t key[48]; canon(d, key, NULL); d[p] -= sg;
        nn += ins(nxt, cap, key);
        if (nn * 10 > cap * 7) { fprintf(stderr, "capacity\n"); return 1; }
      }
    }
    uint8_t *tmp = cur; cur = nxt; nxt = tmp; ncur = nn;
    fprintf(stderr, "depth %d: %llu classes\n", t + 1, (unsigned long long)nn);
  }
  // output rows (dedupe later in python)
  for (u64 i = 0; i < cap; i++) {
    uint8_t *s = cur + i * RW; if (!s[0]) continue;
    int8_t d[45]; memcpy(d, s + 1, NP);
    u64 c[40]; levelcounts(d, N, c);
    int m = maxS(d); int u0 = (N - m) / 2;
    u64 v = leaf(d);
    printf("%llu", (unsigned long long)v);
    for (int u = 0; u <= N; u++) printf(" %llu", (unsigned long long)(u >= u0 ? c[u - u0] : 0));
    printf("\n");
  }
  return 0;
}
