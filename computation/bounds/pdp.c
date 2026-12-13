// pdp.c - multithreaded level-synchronous DP to depth D with frontier volume bound (upper bound),
// or exact when D = N. Levels 0..D-1 stored; depth-D values computed on the fly (no canon needed there).
#define TLS __thread
#define main mm_main
#include "mm.c"
#undef main
#include <pthread.h>
typedef struct { u64 cap, cnt; uint8_t *st; uint8_t *keys; u64 *val; } Level;
static Level LV[32];
static int D, T;
static u64 khash(const uint8_t *k) { u64 h = 1469598103934665603ULL; for (int i = 0; i < NP; i++) { h ^= k[i]; h *= 1099511628211ULL; } h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32; return h; }
static int OVER;
static void lv_alloc(Level *L, u64 cap) { L->cap = cap; L->cnt = 0; L->st = calloc(cap, 1); L->keys = malloc(cap * NP); L->val = NULL; if (!L->st || !L->keys) { fprintf(stderr, "alloc fail\n"); exit(1); } }
static void lv_free(Level *L) { free(L->st); free(L->keys); free(L->val); L->st = NULL; L->keys = NULL; L->val = NULL; }
static void lv_insert(Level *L, const uint8_t *k) {
  u64 i = khash(k) & (L->cap - 1);
  for (u64 probes = 0;; probes++) {
    uint8_t s = __atomic_load_n(&L->st[i], __ATOMIC_ACQUIRE);
    if (s == 0) {
      uint8_t exp = 0;
      if (__atomic_compare_exchange_n(&L->st[i], &exp, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        memcpy(L->keys + i * NP, k, NP);
        __atomic_store_n(&L->st[i], 2, __ATOMIC_RELEASE);
        u64 c = __atomic_add_fetch(&L->cnt, 1, __ATOMIC_RELAXED);
        if (c * 10 > L->cap * 8) __atomic_store_n(&OVER, 1, __ATOMIC_RELAXED);
        return;
      }
      s = exp;
    }
    while (s == 1) s = __atomic_load_n(&L->st[i], __ATOMIC_ACQUIRE);
    if (!memcmp(L->keys + i * NP, k, NP)) return;
    i = (i + 1) & (L->cap - 1);
    if (probes > L->cap) { OVER = 1; return; }
  }
}
static u64 lv_find(Level *L, const uint8_t *k) {
  u64 i = khash(k) & (L->cap - 1);
  for (;;) { if (!L->st[i]) { fprintf(stderr, "missing state\n"); exit(1); } if (!memcmp(L->keys + i * NP, k, NP)) return i; i = (i + 1) & (L->cap - 1); }
}
static int PFASCUT = -1;
static inline int cutstate(const int8_t *cd, int depth) {
  if (PFASCUT < 0) return 0;
  int fas = (depth - maxS(cd)) / 2; return fas > PFASCUT;
}
static int E = 1;   // levels D-E+1..D evaluated on the fly (not stored)
static inline u64 vbd(int8_t *cd, int depth) { int r = N - depth; return r == 0 ? leaf(cd) : (u64)vbound(cd, r); }
typedef struct { u64 b; int p; } PA;
static int pacmp(const void *a, const void *b) { u64 x = ((const PA *)a)->b, y = ((const PA *)b)->b; return x < y ? 1 : (x > y ? -1 : 0); }
// value of a depth-'depth' state computed recursively to depth D; actions ordered by child volume bounds and pruned
// when the bound sum cannot beat the best found (valid: VB is excessive, so deeper values never exceed it)
static u64 FLYEXIT;
typedef struct { u64 cap, cnt; uint8_t *st; uint8_t *keys; u64 *val; } MemoL;
static MemoL FM; static int FMDEPTH = -1;
static int fm_get(const uint8_t *k, u64 *v) {
  u64 i = khash(k) & (FM.cap - 1);
  for (int pr = 0; pr < 4096; pr++) {
    uint8_t s = __atomic_load_n(&FM.st[i], __ATOMIC_ACQUIRE);
    if (s == 0) return 0;
    if (s == 2 && !memcmp(FM.keys + i * NP, k, NP)) { *v = __atomic_load_n(&FM.val[i], __ATOMIC_RELAXED); return 1; }
    i = (i + 1) & (FM.cap - 1);
  }
  return 0;
}
static void fm_put(const uint8_t *k, u64 v) {
  if (FM.cnt * 10 > FM.cap * 7) return;   // full: stop memoizing
  u64 i = khash(k) & (FM.cap - 1);
  for (int pr = 0; pr < 4096; pr++) {
    uint8_t s = __atomic_load_n(&FM.st[i], __ATOMIC_ACQUIRE);
    if (s == 0) {
      uint8_t exp = 0;
      if (__atomic_compare_exchange_n(&FM.st[i], &exp, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        memcpy(FM.keys + i * NP, k, NP); __atomic_store_n(&FM.val[i], v, __ATOMIC_RELAXED);
        __atomic_store_n(&FM.st[i], 2, __ATOMIC_RELEASE); __atomic_add_fetch(&FM.cnt, 1, __ATOMIC_RELAXED); return;
      }
      s = exp;
    }
    while (s == 1) s = __atomic_load_n(&FM.st[i], __ATOMIC_ACQUIRE);
    if (!memcmp(FM.keys + i * NP, k, NP)) return;
    i = (i + 1) & (FM.cap - 1);
  }
}
static u64 fly2(int8_t *cd, int depth, u64 ownb);
static u64 flym(int8_t *cd, int depth, u64 ownb) {   // memoized at depth FMDEPTH
  if (depth != FMDEPTH) return fly2(cd, depth, ownb);
  uint8_t key[48]; int8_t c2[45]; canon(cd, key, NULL); memcpy(c2, key, NP);
  u64 v; if (fm_get(key, &v)) return v;
  v = fly2(c2, depth, ownb); fm_put(key, v); return v;
}
// ownb: the state's own volume bound (or ~0 if unknown); since VB is excessive no action can exceed it,
// so the search stops as soon as an action reaches it.
static u64 fly2(int8_t *cd, int depth, u64 ownb) {
  int r = N - depth;
  if (depth == D || cutstate(cd, depth)) return vbd(cd, depth);
  int acts[45]; int na = allowed(cd, r, acts);
  u64 best = 0;
  if (depth + 1 == D) {
    // order: games among the strongest candidates first (likely to reach ownb early)
    u64 Mx[10]; topmass(cd, depth, Mx);
    int rk[10]; for (int x = 0; x < K; x++) rk[x] = x;
    for (int a = 1; a < K; a++) { int x = rk[a], b = a - 1; while (b >= 0 && Mx[rk[b]] < Mx[x]) { rk[b + 1] = rk[b]; b--; } rk[b + 1] = x; }
    int pos[10]; for (int a = 0; a < K; a++) pos[rk[a]] = a;
    PA pa[45];
    for (int ai = 0; ai < na; ai++) { int p = acts[ai]; int a = pos[PI[p]], b = pos[PJ[p]]; pa[ai].p = p; pa[ai].b = ~(u64)((a > b ? a : b) * 16 + (a < b ? a : b)); }
    qsort(pa, na, sizeof(PA), pacmp);
    for (int ai = 0; ai < na; ai++) {
      int p = pa[ai].p;
      cd[p]++; u64 v = vbd(cd, depth + 1); cd[p] -= 2; v += vbd(cd, depth + 1); cd[p]++;
      if (v > best) { best = v; if (best >= ownb) { FLYEXIT++; break; } }
    }
    return best;
  }
  PA pa[45];
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u64 v = vbd(cd, depth + 1); cd[p] -= 2; v += vbd(cd, depth + 1); cd[p]++;
    pa[ai].b = v; pa[ai].p = p;
  }
  qsort(pa, na, sizeof(PA), pacmp);
  for (int ai = 0; ai < na; ai++) {
    if (pa[ai].b <= best) break;
    int p = pa[ai].p;
    cd[p]++; u64 b1 = vbd(cd, depth + 1); u64 v = flym(cd, depth + 1, b1); cd[p] -= 2;
    u64 b2 = vbd(cd, depth + 1);
    if (v + b2 <= best) { cd[p]++; continue; }
    v += flym(cd, depth + 1, b2); cd[p]++;
    if (v > best) { best = v; if (best >= ownb) { FLYEXIT++; break; } }
  }
  return best;
}
static u64 fly(int8_t *cd, int depth) { return fly2(cd, depth, depth == D ? 0 : vbd(cd, depth)); }
static int PHASE, CUR; static u64 NEXTCHUNK; static u64 CHUNK = 256;
static void *worker(void *arg) {
  (void)arg;
  Level *L = &LV[CUR];
  for (;;) {
    u64 a = __atomic_fetch_add(&NEXTCHUNK, CHUNK, __ATOMIC_RELAXED);
    if (a >= L->cap) break;
    u64 b = a + CHUNK < L->cap ? a + CHUNK : L->cap;
    for (u64 i = a; i < b; i++) {
      if (L->st[i] != 2) continue;
      int8_t cd[45]; memcpy(cd, L->keys + i * NP, NP);
      int r = N - CUR;
      int acts[45]; int na = allowed(cd, r, acts);
      if (PHASE == 0) {             // forward: insert children into level CUR+1
        if (OVER) return NULL;
        for (int ai = 0; ai < na; ai++) for (int sg = -1; sg <= 1; sg += 2) {
          int p = acts[ai]; uint8_t key[48];
          cd[p] += sg;
          if (cutstate(cd, CUR + 1)) { cd[p] -= sg; continue; }
          canon(cd, key, NULL); cd[p] -= sg;
          lv_insert(&LV[CUR + 1], key);
        }
      } else if (CUR + E >= D) {    // backward, children evaluated on the fly: prune inside fly
        L->val[i] = fly(cd, CUR);
      } else {                      // backward
        u64 best = 0;
        for (int ai = 0; ai < na; ai++) {
          int p = acts[ai]; u64 v = 0;
          for (int sg = -1; sg <= 1; sg += 2) {
            cd[p] += sg;
            if (CUR + E >= D) v += fly(cd, CUR + 1);
            else if (cutstate(cd, CUR + 1)) v += vbd(cd, CUR + 1);
            else { uint8_t key[48]; canon(cd, key, NULL); v += LV[CUR + 1].val[lv_find(&LV[CUR + 1], key)]; }
            cd[p] -= sg;
          }
          if (v > best) best = v;
        }
        L->val[i] = best;
      }
    }
  }
  return NULL;
}
static void run_phase(int phase, int cur) {
  PHASE = phase; CUR = cur; NEXTCHUNK = 0;
  pthread_t th[256];
  for (int t = 0; t < T; t++) pthread_create(&th[t], NULL, worker, NULL);
  for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
}
/* strategy dump (requires all levels kept): argmax recomputed from stored child values / on-the-fly values */
static FILE *JF; static int KEEP;
static u64 nodeval(int8_t *cd, int depth) {   // value of state at depth (canonical not required)
  if (depth > D - E) return fly(cd, depth);
  uint8_t key[48]; canon(cd, key, NULL); return LV[depth].val[lv_find(&LV[depth], key)];
}
static void jdump(int8_t *d, int depth) {
  int r = N - depth;
  if (r == 0) { fputs("{}", JF); return; }
  uint8_t key[48]; int perm[10]; canon(d, key, perm);
  int8_t cd[45]; memcpy(cd, key, NP);
  int acts[45]; int na = allowed(cd, r, acts);
  u64 best = 0; int bp = -1;
  for (int ai = 0; ai < na; ai++) {
    int p = acts[ai];
    cd[p]++; u64 v = nodeval(cd, depth + 1); cd[p] -= 2; v += nodeval(cd, depth + 1); cd[p]++;
    if (v > best || bp < 0) { best = v; bp = p; }
  }
  int i = perm[PI[bp]], j = perm[PJ[bp]];
  fprintf(JF, "{\"play\":[%d,%d],\"win\":", i, j);
  int q = PID[i][j]; int sg = i < j ? 1 : -1;
  d[q] += sg; jdump(d, depth + 1); fputs(",\"loss\":", JF); d[q] -= 2 * sg; jdump(d, depth + 1); d[q] += sg;
  fputc('}', JF);
}

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: pdp R|W K N D threads [E] [restrict_m]\n"); return 1; }
  KIND = argv[1][0] == 'W'; K = atoi(argv[2]); N = atoi(argv[3]); D = atoi(argv[4]); T = atoi(argv[5]);
  MODE = 2; if (argc > 6) E = atoi(argv[6]); if (argc > 7) { RM = atoi(argv[7]); if (RM < K) MODE = 1; }
  if (argc > 8) { KEEP = 1; if (D != N) { fprintf(stderr, "dump needs D=N\n"); return 1; } }
  init_pairs(); init_binom();
  if (getenv("FASCUT")) PFASCUT = atoi(getenv("FASCUT"));
  lv_alloc(&LV[0], 1024); uint8_t z[45] = {0}; lv_insert(&LV[0], z);
  double grow = 8;
  for (int t = 0; t + E < D; t++) {
    u64 want = (u64)(LV[t].cnt * grow * 1.6) + 1024, cap = 1024; while (cap < want) cap <<= 1;
    for (;;) {
      lv_alloc(&LV[t + 1], cap); OVER = 0;
      run_phase(0, t);
      if (!OVER) break;
      lv_free(&LV[t + 1]); cap <<= 1; fprintf(stderr, "  level %d: grow to %llu\n", t + 1, (unsigned long long)cap);
    }
    grow = (double)LV[t + 1].cnt / LV[t].cnt;
    fprintf(stderr, "level %d: %llu states (cap %llu)\n", t + 1, (unsigned long long)LV[t + 1].cnt, (unsigned long long)LV[t + 1].cap);
  }
  if (E >= 2 && getenv("FMLOG")) {
    FMDEPTH = D - E + 1; FM.cap = 1ULL << atoi(getenv("FMLOG")); FM.cnt = 0;
    FM.st = calloc(FM.cap, 1); FM.keys = malloc(FM.cap * NP); FM.val = malloc(FM.cap * 8);
  }
  for (int t = D - E; t >= 0; t--) {
    LV[t].val = malloc(LV[t].cap * 8);
    run_phase(1, t);
    if (t + E < D && !KEEP) lv_free(&LV[t + 1]);
    fprintf(stderr, "backward level %d done (fly memo %llu, exits %llu)\n", t, (unsigned long long)FM.cnt, (unsigned long long)FLYEXIT);
  }
  u64 v = LV[0].val[lv_find(&LV[0], z)];
  if (KEEP) {
    JF = fopen(argv[8], "w");
    fprintf(JF, "{\"K\":%d,\"N\":%d,\"objective\":\"%s\",\"tree\":", K, N, KIND ? "W" : "R");
    int8_t d0[45] = {0}; jdump(d0, 0); fputs("}\n", JF); fclose(JF);
  }
  u128 den = 1; for (int i = 2; i <= K; i++) den *= i; for (int i = 0; i < N; i++) den *= 3;
  printf("%s K=%d N=%d mode=pdp%s param=%d from=0 num=%llu den=%llu states=0\n", KIND ? "W" : "R", K, N, MODE == 1 ? "restr" : "", D, (unsigned long long)v, (unsigned long long)den);
  return 0;
}
