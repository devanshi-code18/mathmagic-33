// gshard: sharded refutation tools for g(K) (built on T4's gsearch_big search, canonical form and dump_neg).
//   gshard children K t poset              canonical form of poset, e, and for every incomparable pair of the
//                                          canonical poset: count-refuted ("C") or both children (canonical, perm)
//   gshard shard K t poset tbits nodecap [certfile|-]   refute f(poset) >= t with a fresh memo; BIG if the
//                                          node cap or the table is exceeded; dump the certificate (root = entry 0)
// poset: hex rows "r0,r1,..." (row i = elements above i), as in T4's certificates.
#define main gbig_main_unused
#include "gshard_core.cpp"
#undef main
static Pos parsePos(const char *s) {
  Pos p; memset(&p, 0, sizeof p); int i = 0; const char *c = s;
  while (*c && i < NN) { p.up[i++] = (msk)strtoul(c, (char **)&c, 16); if (*c == ',') c++; }
  for (int a = 0; a < NN; a++) for (msk m = p.up[a]; m; m &= m - 1) p.dn[__builtin_ctz(m)] |= 1u << a;
  return p;
}
static void setup(int K, int tbits) {
  NN = K; FULL = (1u << NN) - 1;
  F = (cnt_t *)malloc(sizeof(cnt_t) << NN); Bc = (cnt_t *)malloc(sizeof(cnt_t) << NN);
  stampv = (uint32_t *)calloc((size_t)1 << NN, 4); dsl = (uint32_t *)malloc((size_t)4 << NN);
  TCAP = 1ull << tbits; TMASK = TCAP - 1; Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  if (!Tab) { fprintf(stderr, "alloc fail\n"); exit(1); }
}
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: see header\n"); return 2; }
  string mode = argv[1]; int K = atoi(argv[2]), t = atoi(argv[3]);
  if (mode == "children") {
    setup(K, 4);
    Pos p0 = parsePos(argv[4]);
    CanonOut co = canon(p0); Pos q = relabel(p0, co.perm);
    cnt_t Nab[NMAX][NMAX]; cnt_t e = count_pairs(q, Nab);
    printf("CANON %s\nE %llu\n", posstr(q).c_str(), (unsigned long long)e);
    cnt_t need = ((cnt_t)1) << (t - 1);
    for (int a = 0; a < NN; a++) for (msk m = incm(q, a) & ~((2u << a) - 1); m; m &= m - 1) {
      int b = __builtin_ctz(m); cnt_t x = Nab[a][b];
      if (min(x, e - x) < need) { printf("PAIR %d %d C\n", a, b); continue; }
      Pos c[2] = {q, q}; addrel(c[0], a, b); addrel(c[1], b, a);
      CanonOut c0 = canon(c[0]), c1 = canon(c[1]);
      printf("PAIR %d %d %llu %llu %s %s %s %s\n", a, b, (unsigned long long)x, (unsigned long long)(e - x),
             posstr(relabel(c[0], c0.perm)).c_str(), permstr(c0.perm).c_str(),
             posstr(relabel(c[1], c1.perm)).c_str(), permstr(c1.perm).c_str());
    }
    return 0;
  }
  if (mode == "shard") {
    int tbits = atoi(argv[5]); NODECAP = strtoull(argv[6], 0, 10);
    const char *cert = argc > 7 ? argv[7] : nullptr;
    setup(K, tbits);
    Pos p0 = parsePos(argv[4]);
    CanonOut co = canon(p0); Pos q = relabel(p0, co.perm);
    auto t0 = chrono::steady_clock::now();
    bool r = solve(q, t);
    double ts = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (ABORT) { printf("RESULT BIG nodes=%llu table=%llu time=%.2f\n", nodes, tcount, ts); return 0; }
    printf("RESULT %s nodes=%llu table=%llu time=%.2f\n", r ? "TRUE" : "FALSE", nodes, tcount, ts); fflush(stdout);
    if (!r && cert) {
      NODECAP = ~0ull;
      if (getenv("HASHOUT")) HASHOUT = fopen(getenv("HASHOUT"), "wb");
      FILE *out = fopen(strcmp(cert, "-") ? cert : "/dev/null", "w");
      dump_neg(q, t, out); fclose(out); if (HASHOUT) fclose(HASHOUT);
      if (ABORT || tableFull) { printf("DUMPABORT\n"); return 0; }
      double td = chrono::duration<double>(chrono::steady_clock::now() - t0).count() - ts;
      printf("DUMP time=%.2f nodes_after=%llu table_after=%llu\n", td, nodes, tcount);
    }
    return 0;
  }
  return 2;
}
