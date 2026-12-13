// creplay.c - independent streaming replay of a strategy JSON (no canonical forms, no memo; raw win counts).
// Leaf value: R: max_s prod_{i above j} 2^{w_ij}; W: max_x sum_{s top x} prod 2^{w_ij}. Prints sum and K! 3^N.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static char *buf; static size_t pos, len;
static int K, N, OBJ;  // OBJ 0 = R, 1 = W
static int w[10][10];
static long nleaves;
static void ws(void) { while (pos < len && (buf[pos] == ' ' || buf[pos] == '\n' || buf[pos] == ',')) pos++; }
static int expect(const char *s) { ws(); size_t n = strlen(s); if (strncmp(buf + pos, s, n)) return 0; pos += n; return 1; }
static long num(void) { ws(); long v = 0; int sg = 1; if (buf[pos] == '-') { sg = -1; pos++; } while (buf[pos] >= '0' && buf[pos] <= '9') v = v * 10 + (buf[pos++] - '0'); return v * sg; }
static u128 leafval(void) {
  int F = 1 << K;
  static int rs[10][1024];
  for (int x = 0; x < K; x++) for (int T = 0; T < F; T++) { int s = 0; for (int j = 0; j < K; j++) if (T >> j & 1) s += w[x][j]; rs[x][T] = s; }
  if (OBJ == 0) {
    static int h[1024]; h[0] = 0;
    for (int T = 1; T < F; T++) { int b = -1; for (int x = 0; x < K; x++) if (T >> x & 1) { int v = h[T ^ (1 << x)] + rs[x][T ^ (1 << x)]; if (v > b) b = v; } h[T] = b; }
    return (u128)1 << h[F - 1];
  }
  static u128 g[1024]; g[0] = 1;
  for (int T = 1; T < F; T++) { u128 s = 0; for (int x = 0; x < K; x++) if (T >> x & 1) s += g[T ^ (1 << x)] << rs[x][T ^ (1 << x)]; g[T] = s; }
  u128 b = 0; for (int x = 0; x < K; x++) { u128 v = g[(F - 1) ^ (1 << x)] << rs[x][(F - 1) ^ (1 << x)]; if (v > b) b = v; }
  return b;
}
static u128 node(int depth) {
  ws();
  if (!expect("{")) { fprintf(stderr, "parse error at %zu\n", pos); exit(1); }
  ws();
  if (buf[pos] == '}') { pos++; if (depth != N) { fprintf(stderr, "leaf at depth %d\n", depth); exit(1); } nleaves++; return leafval(); }
  if (!expect("\"play\":[")) { fprintf(stderr, "expected play at %zu\n", pos); exit(1); }
  int i = num(); ws(); int j = num(); expect("]");
  if (i == j || i < 0 || j < 0 || i >= K || j >= K) { fprintf(stderr, "bad play\n"); exit(1); }
  if (!expect("\"win\":")) { fprintf(stderr, "expected win\n"); exit(1); }
  w[i][j]++; u128 a = node(depth + 1); w[i][j]--;
  if (!expect("\"loss\":")) { fprintf(stderr, "expected loss\n"); exit(1); }
  w[j][i]++; u128 b = node(depth + 1); w[j][i]--;
  if (!expect("}")) { fprintf(stderr, "expected }\n"); exit(1); }
  return a + b;
}
static void p128(u128 x) { char s[50]; int n = 0; if (!x) s[n++] = '0'; while (x) { s[n++] = '0' + (int)(x % 10); x /= 10; } while (n) putchar(s[--n]); }
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "rb"); fseek(f, 0, SEEK_END); len = ftell(f); fseek(f, 0, SEEK_SET);
  buf = malloc(len + 1); if (fread(buf, 1, len, f) != len) return 1; buf[len] = 0; fclose(f);
  pos = 0; expect("{"); expect("\"K\":"); K = num(); expect("\"N\":"); N = num(); expect("\"objective\":\"");
  OBJ = buf[pos] == 'W'; pos++; expect("\""); expect("\"tree\":");
  u128 s = node(0);
  u128 den = 1; for (int i = 2; i <= K; i++) den *= i; for (int i = 0; i < N; i++) den *= 3;
  printf("creplay %s: %c K=%d N=%d leaves=%ld num=", argv[1], OBJ ? 'W' : 'R', K, N, nleaves); p128(s); printf(" den="); p128(den); printf("\n");
  if (nleaves != (1L << N)) { printf("LEAF COUNT MISMATCH\n"); return 1; }
  return 0;
}
