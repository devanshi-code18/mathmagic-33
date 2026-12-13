// T_K: max N such that some strategy keeps every leaf consistent (each game between incomparable players).
// T(P) = 0 if P total, else 1 + max over incomparable {a,b} of min(T(P+a>b), T(P+b>a)); T(P) <= floor(log2 e(P)).
#define main mm_main
#include "mm.c"
#undef main
static int lg2(u64 x) { int l = -1; while (x) { l++; x >>= 1; } return l; }
// poset as d-matrix: d[p] = +1 if PI above PJ, -1 if below, 0 incomparable
static u64 linext(const int8_t *d) {
  int M[10][10]; tomat(d, M);
  int above[10] = {0};
  for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) if (M[j][i] > 0) above[i] |= 1 << j;
  static u64 f[1024]; int F = 1 << K;
  memset(f, 0, sizeof(u64) * F); f[0] = 1;
  for (int S = 0; S < F; S++) if (f[S]) for (int x = 0; x < K; x++) if (!(S >> x & 1) && (above[x] & ~S) == 0) f[S | 1 << x] += f[S];
  return f[F - 1];
}
static void addrel(int8_t *d, int a, int b) {   // a above b, transitive closure
  int M[10][10]; tomat(d, M);
  int up[10], dn[10];
  for (int i = 0; i < K; i++) { up[i] = 1 << i; dn[i] = 1 << i; for (int j = 0; j < K; j++) { if (M[j][i] > 0) up[i] |= 1 << j; if (M[i][j] > 0) dn[i] |= 1 << j; } }
  for (int x = 0; x < K; x++) if (up[a] >> x & 1) for (int y = 0; y < K; y++) if (dn[b] >> y & 1) { int p = PID[x][y]; d[p] = x < y ? 1 : -1; }
}
static int T(const int8_t *d0) {
  uint8_t key[48]; canon(d0, key + 1, NULL); key[0] = 0;
  long f = hfind(key); if (f >= 0) return (int)HV[f];
  int8_t d[45]; memcpy(d, key + 1, NP);
  u64 e = linext(d);
  int cap = lg2(e), best = 0;
  if (e > 1) {
    typedef struct { int p; u64 m; } PR; PR pr[45]; int n = 0;
    for (int p = 0; p < NP; p++) if (d[p] == 0) {
      int8_t c[45]; memcpy(c, d, NP); addrel(c, PI[p], PJ[p]); u64 e1 = linext(c); u64 e2 = e - e1;
      pr[n].p = p; pr[n].m = e1 < e2 ? e1 : e2; n++;
    }
    for (int a = 1; a < n; a++) { PR x = pr[a]; int b = a - 1; while (b >= 0 && pr[b].m < x.m) { pr[b + 1] = pr[b]; b--; } pr[b + 1] = x; }
    for (int a = 0; a < n && best < cap; a++) {
      if (1 + lg2(pr[a].m) <= best) break;
      int p = pr[a].p;
      int8_t c1[45], c2[45]; memcpy(c1, d, NP); memcpy(c2, d, NP);
      addrel(c1, PI[p], PJ[p]); addrel(c2, PJ[p], PI[p]);
      int t1 = T(c1); if (1 + t1 <= best) continue;
      int t2 = T(c2); int v = 1 + (t1 < t2 ? t1 : t2);
      if (v > best) best = v;
    }
  }
  hput(key, (u64)best, 0);
  return best;
}
static FILE *JF;
static void jdump(int8_t *d, int t) {   // labeled poset d, t comparisons left, T(d) >= t
  if (t == 0) { fputs("{}", JF); return; }
  for (int p = 0; p < NP; p++) if (d[p] == 0) {
    int8_t c1[45], c2[45]; memcpy(c1, d, NP); memcpy(c2, d, NP);
    addrel(c1, PI[p], PJ[p]); addrel(c2, PJ[p], PI[p]);
    if (T(c1) >= t - 1 && T(c2) >= t - 1) {
      fprintf(JF, "{\"play\":[%d,%d],\"win\":", PI[p], PJ[p]); jdump(c1, t - 1);
      fputs(",\"loss\":", JF); jdump(c2, t - 1); fputc('}', JF); return;
    }
  }
  fprintf(stderr, "jdump: no pair\n"); exit(1);
}
int main(int argc, char **argv) {
  K = atoi(argv[1]); init_pairs(); KL = NP + 1; hinit(1 << 16);
  int8_t d[45] = {0};
  int t = T(d);
  printf("K=%d T_K=%d (floor log2 K! = %d) posets=%llu\n", K, t, lg2(linext(d)), (unsigned long long)HCNT);
  if (argc > 2) { int n = atoi(argv[2]); if (n > t) return 1; JF = fopen(argv[3], "w");
    fprintf(JF, "{\"K\":%d,\"N\":%d,\"objective\":\"R\",\"tree\":", K, n); jdump(d, n); fputs("}\n", JF); fclose(JF); }
}
