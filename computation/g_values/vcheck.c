/* vcheck.c -- fast port of verify.py (same certificate semantics, independent of gsearch.cpp).
   Algorithms: Warshall closure, linear extensions by top-down memo over remaining sets,
   explicit relabel comparison. Two passes over the certificate file.
   Build: zig cc -O2 -o vcheck vcheck.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned long long u64;
static int n;
static int nent;
static uint32_t *P;     /* nent * n masks */
static int8_t *Tv;      /* t per entry */
static char *Ty;        /* type per entry */

static void die(const char *m, long id) { fprintf(stderr, "FAIL: %s (entry %ld)\n", m, id); exit(1); }

static int parse_poset(const char *s, uint32_t *up) {
  int k = 0; const char *p = s;
  while (*p && *p != ' ') {
    unsigned v = (unsigned)strtoul(p, (char **)&p, 16);
    up[k++] = (uint32_t)v;
    if (*p == ',') p++;
  }
  return k;
}

static void check_order(const uint32_t *up, long id) {
  for (int i = 0; i < n; i++) {
    if ((up[i] >> i) & 1) die("reflexive", id);
    for (int j = 0; j < n; j++) if ((up[i] >> j) & 1) if (up[j] & ~up[i]) die("not transitive", id);
  }
}

static void closure_add(const uint32_t *up, int a, int b, uint32_t *out, long id) {
  for (int i = 0; i < n; i++) out[i] = up[i];
  out[a] |= (uint32_t)(1u << b);
  for (int k = 0; k < n; k++) {
    uint32_t bk = (uint32_t)(1u << k), rk = out[k];
    for (int i = 0; i < n; i++) if (out[i] & bk) out[i] |= rk;
  }
  for (int i = 0; i < n; i++) if ((out[i] >> i) & 1) die("cycle", id);
}

static int comparable(const uint32_t *up, int a, int b) { return ((up[a] >> b) & 1) || ((up[b] >> a) & 1); }

static int is_total(const uint32_t *up) {
  for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) if (!comparable(up, a, b)) return 0;
  return 1;
}

static int relabel_equal(const uint32_t *child, const int *perm, const uint32_t *target) {
  for (int i = 0; i < n; i++) {
    unsigned m = 0;
    for (int j = 0; j < n; j++) if ((child[i] >> j) & 1) m |= 1u << perm[j];
    if (m != target[perm[i]]) return 0;
  }
  return 1;
}

static u64 memo[1 << 22]; static uint32_t mstamp[1 << 22], curst = 0;
static uint32_t below[32];
static u64 cnt(unsigned rem) {
  if (rem == 0) return 1;
  if (mstamp[rem] == curst) return memo[rem];
  u64 tot = 0;
  for (unsigned r = rem; r; r &= r - 1) {
    int x = __builtin_ctz(r);
    if ((below[x] & rem) == 0) tot += cnt(rem & ~(1u << x));
  }
  mstamp[rem] = curst; memo[rem] = tot;
  return tot;
}
static u64 count_ext(const uint32_t *up) {
  for (int j = 0; j < n; j++) below[j] = 0;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((up[i] >> j) & 1) below[j] |= (uint32_t)(1u << i);
  curst++;
  if (curst == 0) { memset(mstamp, 0, sizeof mstamp); curst = 1; }
  return cnt((1u << n) - 1);
}

static int parse_perm(const char *s, int *perm, long id) {
  int seen[32] = {0};
  for (int i = 0; i < n; i++) {
    char c = s[i]; int v = (c >= '0' && c <= '9') ? c - '0' : (c >= 'a' && c <= 'v') ? c - 'a' + 10 : -1;
    if (v < 0 || v >= n || seen[v]) die("bad perm", id);
    seen[v] = 1; perm[i] = v;
  }
  return 1;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: vcheck cert\n"); return 2; }
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror("open"); return 2; }
  size_t cap = 1 << 16; char *line = malloc(cap);
  int T;
  if (!fgets(line, (int)cap, f)) die("empty", -1);
  if (sscanf(line, "K %d ROOT 0 T %d", &n, &T) != 2) die("bad header", -1);
  if (n > 22) die("n > 22 unsupported", -1);
  /* pass 1 */
  long maxid = -1, cnum = 0;
  ssize_t len;
  size_t lcap = cap;
  while ((len = getline(&line, &lcap, f)) > 0) { cnum++; }
  nent = (int)cnum;
  P = calloc((size_t)nent * n, sizeof(uint32_t)); Tv = calloc(nent, 1); Ty = calloc(nent, 1);
  char *seenid = calloc(nent, 1);
  rewind(f); getline(&line, &lcap, f);
  while ((len = getline(&line, &lcap, f)) > 0) {
    char ty; long id; int t; int off = 0;
    if (sscanf(line, "%c %ld %d %n", &ty, &id, &t, &off) < 3) die("bad line", -1);
    if (id < 0 || id >= nent || seenid[id]) die("bad id", id);
    seenid[id] = 1; Ty[id] = ty; Tv[id] = (int8_t)t;
    if (parse_poset(line + off, P + (size_t)id * n) != n) die("bad poset", id);
    if (id > maxid) maxid = id;
  }
  if (maxid != nent - 1) die("ids not dense", maxid);
  /* root */
  for (int i = 0; i < n; i++) if (P[i]) die("root not antichain", 0);
  if (Tv[0] != T) die("root t", 0);
  char kind = Ty[0];
  /* pass 2 */
  rewind(f); getline(&line, &lcap, f);
  long done = 0;
  while ((len = getline(&line, &lcap, f)) > 0) {
    char ty; long id; int t; int off = 0;
    sscanf(line, "%c %ld %d %n", &ty, &id, &t, &off);
    const uint32_t *up = P + (size_t)id * n;
    check_order(up, id);
    char *p = line + off; while (*p && *p != ' ' && *p != '\n') p++;
    uint32_t child[32]; int perm[32];
    if (kind == 'P') {
      if (ty != 'P') die("mixed kinds", id);
      if (t < 2) die("t<2", id);
      int a, b; int c[2]; char ps[2][32]; 
      if (sscanf(p, " %d %d %d %31s %d %31s", &a, &b, &c[0], ps[0], &c[1], ps[1]) != 6) die("bad P line", id);
      if (a < 0 || b < 0 || a >= n || b >= n || a == b || comparable(up, a, b)) die("redundant comparison", id);
      for (int k = 0; k < 2; k++) {
        if (k == 0) closure_add(up, a, b, child, id); else closure_add(up, b, a, child, id);
        if (t - 1 == 0) continue;
        if (t - 1 == 1) { if (is_total(child)) die("child total", id); continue; }
        if (c[k] < 0 || c[k] >= nent) die("bad child id", id);
        if (Tv[c[k]] < t - 1) die("child t too small", id);
        parse_perm(ps[k], perm, id);
        if (!relabel_equal(child, perm, P + (size_t)c[k] * n)) die("relabel mismatch", id);
      }
    } else {
      if (n > 20) die("negative certificates need n <= 20 (64-bit counts)", id);
      if (ty == 'E') { if (count_ext(up) >= (1ull << t)) die("E count", id); done++; continue; }
      if (ty != 'N' || t < 1) die("bad N", id);
      u64 need = 1ull << (t - 1);
      u64 e = 0; int haveE = 0;
      static uint8_t seen[32][32]; memset(seen, 0, sizeof seen);
      int nitems = 0;
      while (*p == ' ') {
        p++;
        if (*p == '\n' || *p == 0) break;
        int a = (int)strtol(p, &p, 10); if (*p++ != ':') die("item", id);
        int b = (int)strtol(p, &p, 10); if (*p++ != ':') die("item", id);
        if (a < 0 || b <= a || b >= n || comparable(up, a, b) || seen[a][b]) die("bad pair", id);
        seen[a][b] = 1; nitems++;
        if (*p == 'C') {
          p++;
          if (!haveE) { e = count_ext(up); haveE = 1; }
          closure_add(up, a, b, child, id);
          u64 e1 = count_ext(child);
          u64 mn = e1 < e - e1 ? e1 : e - e1;
          if (mn >= need) die("count refutation fails", id);
        } else {
          int d = (int)strtol(p, &p, 10); if (*p++ != ':') die("item", id);
          long c = strtol(p, &p, 10); if (*p++ != ':') die("item", id);
          char ps[32]; int k = 0; while (*p && *p != ' ' && *p != '\n' && k < 31) ps[k++] = *p++; ps[k] = 0;
          if (d == 0) closure_add(up, a, b, child, id); else closure_add(up, b, a, child, id);
          if (c < 0 || c >= nent) die("bad child id", id);
          if (Tv[c] > t - 1) die("child claim too weak", id);
          parse_perm(ps, perm, id);
          if (!relabel_equal(child, perm, P + (size_t)c * n)) die("relabel mismatch", id);
        }
      }
      int npairs = 0;
      for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) if (!comparable(up, a, b)) { npairs++; if (!seen[a][b]) die("missing pair", id); }
      if (npairs != nitems) die("pair count", id);
    }
    done++;
  }
  if (done != nent) die("count mismatch", done);
  printf("%s: OK  f(antichain_%d) %s %d  (%d entries)\n", argv[1], n, kind == 'P' ? ">=" : "<", T, nent);
  return 0;
}
