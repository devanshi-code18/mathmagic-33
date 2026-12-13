// gsearch3.cpp -- exact search for g(K) with ordinal-sum (series) decomposition.
// f(P (+) Q) = f(P) + f(Q)  (THEORY.md, Theorem A), so f is computed on series-indecomposable posets only.
// Build: zig c++ -O2 -std=c++17 -o gsearch3 gsearch3.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <map>
#include <string>
#include <functional>
#include <chrono>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef uint32_t msk;
typedef unsigned __int128 cnt_t;
#define NMAX 22

struct Pos { int n; msk up[NMAX], dn[NMAX]; };
static inline msk fullm(int n) { return (n >= 32) ? ~0u : ((1u << n) - 1); }
static inline msk incm(const Pos &p, int i) { return fullm(p.n) & ~(p.up[i] | p.dn[i] | (1u << i)); }
static inline void addrel(Pos &p, int a, int b) {
  msk U = (1u << b) | p.up[b], D = (1u << a) | p.dn[a];
  for (msk m = D; m; m &= m - 1) p.up[__builtin_ctz(m)] |= U;
  for (msk m = U; m; m &= m - 1) p.dn[__builtin_ctz(m)] |= D;
}
static Pos relabel(const Pos &p, const int *perm) {
  Pos q; memset(&q, 0, sizeof q); q.n = p.n;
  for (int i = 0; i < p.n; i++) {
    msk u = 0, d = 0;
    for (msk m = p.up[i]; m; m &= m - 1) u |= 1u << perm[__builtin_ctz(m)];
    for (msk m = p.dn[i]; m; m &= m - 1) d |= 1u << perm[__builtin_ctz(m)];
    q.up[perm[i]] = u; q.dn[perm[i]] = d;
  }
  return q;
}
// induced subposet on element list (in given order)
static Pos induced(const Pos &p, const vector<int> &els) {
  Pos q; memset(&q, 0, sizeof q); q.n = (int)els.size();
  int loc[NMAX]; for (int i = 0; i < p.n; i++) loc[i] = -1;
  for (int i = 0; i < q.n; i++) loc[els[i]] = i;
  for (int i = 0; i < q.n; i++) {
    int x = els[i];
    for (msk m = p.up[x]; m; m &= m - 1) { int y = loc[__builtin_ctz(m)]; if (y >= 0) q.up[i] |= 1u << y; }
    for (msk m = p.dn[x]; m; m &= m - 1) { int y = loc[__builtin_ctz(m)]; if (y >= 0) q.dn[i] |= 1u << y; }
  }
  return q;
}
// series decomposition: element lists bottom -> top
static void series(const Pos &p, vector<vector<int>> &comps) {
  comps.clear();
  int ord[NMAX]; for (int i = 0; i < p.n; i++) ord[i] = i;
  sort(ord, ord + p.n, [&](int a, int b) { return __builtin_popcount(p.dn[a]) < __builtin_popcount(p.dn[b]); });
  msk full = fullm(p.n), S = 0, common = full; vector<int> cur;
  for (int k = 0; k < p.n; k++) {
    int x = ord[k]; S |= 1u << x; common &= p.up[x]; cur.push_back(x);
    msk rest = full & ~S;
    if ((common & rest) == rest) { comps.push_back(cur); cur.clear(); common = full; }
  }
}

// ---------------- linear extension counts ----------------
static cnt_t *F, *Bc;
static uint32_t *stampv, curstamp = 0;
static uint32_t *dsl;
static cnt_t count_pairs(const Pos &p, cnt_t (*Nab)[NMAX]) {
  msk FULL = fullm(p.n);
  curstamp++;
  int nd = 0; dsl[nd++] = 0; stampv[0] = curstamp; F[0] = 1;
  for (int qi = 0; qi < nd; qi++) {
    msk S = dsl[qi]; cnt_t f = F[S];
    for (msk m = FULL & ~S; m; m &= m - 1) {
      int x = __builtin_ctz(m);
      if (p.dn[x] & ~S) continue;
      msk T = S | (1u << x);
      if (stampv[T] != curstamp) { stampv[T] = curstamp; F[T] = 0; dsl[nd++] = T; }
      F[T] += f;
    }
  }
  if (!Nab) return F[FULL];
  for (int qi = nd - 1; qi >= 0; qi--) {
    msk S = dsl[qi];
    if (S == FULL) { Bc[S] = 1; continue; }
    cnt_t b = 0;
    for (msk m = FULL & ~S; m; m &= m - 1) { int x = __builtin_ctz(m); if (p.dn[x] & ~S) continue; b += Bc[S | (1u << x)]; }
    Bc[S] = b;
  }
  for (int a = 0; a < p.n; a++) for (int b = 0; b < p.n; b++) Nab[a][b] = 0;
  msk inc[NMAX]; for (int a = 0; a < p.n; a++) inc[a] = incm(p, a);
  for (int qi = 0; qi < nd; qi++) {
    msk S = dsl[qi];
    for (msk m = FULL & ~S; m; m &= m - 1) {
      int a = __builtin_ctz(m);
      if (p.dn[a] & ~S) continue;
      msk bm = inc[a] & ~S & ~((2u << a) - 1);
      if (!bm) continue;
      cnt_t w = F[S] * Bc[S | (1u << a)];
      for (; bm; bm &= bm - 1) Nab[a][__builtin_ctz(bm)] += w;
    }
  }
  return F[FULL];
}
static inline int flog2(cnt_t x) { u64 hi = (u64)(x >> 64); return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((u64)x); }

// ---------------- canonical form ----------------
struct Key { u64 w[4]; };
static inline bool klt(const Key &a, const Key &b) { for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return false; }
static inline bool keq(const Key &a, const Key &b) { return !memcmp(a.w, b.w, sizeof a.w); }
static inline void kset(Key &k, int b) { k.w[b >> 6] |= 1ull << (b & 63); }
static int cs; static msk lup[NMAX], ldn[NMAX];
static Key bestkey; static int bestord[NMAX]; static bool havebest;
static int ngens; static int8_t gens[64][NMAX];
static inline int pidx(int i, int j) { return j * (j - 1) / 2 + i; }
static void refine(int *col) {
  int ncells = 0;
  { bool seen[NMAX] = {0}; for (int v = 0; v < cs; v++) if (!seen[col[v]]) { seen[col[v]] = 1; ncells++; } }
  while (ncells < cs) {
    uint8_t sig[NMAX][2 * NMAX + 1];
    int L = 2 * cs + 1;
    for (int v = 0; v < cs; v++) {
      memset(sig[v], 0, L); sig[v][0] = (uint8_t)col[v];
      for (msk m = lup[v]; m; m &= m - 1) sig[v][1 + col[__builtin_ctz(m)]]++;
      for (msk m = ldn[v]; m; m &= m - 1) sig[v][1 + cs + col[__builtin_ctz(m)]]++;
    }
    int idx[NMAX]; for (int i = 0; i < cs; i++) idx[i] = i;
    sort(idx, idx + cs, [&](int x, int y) { return memcmp(sig[x], sig[y], L) < 0; });
    int nc = 0, newcol[NMAX];
    for (int i = 0; i < cs; i++) {
      if (i == 0 || memcmp(sig[idx[i]], sig[idx[i - 1]], L) != 0) { newcol[idx[i]] = i; nc++; }
      else newcol[idx[i]] = newcol[idx[i - 1]];
    }
    for (int v = 0; v < cs; v++) col[v] = newcol[v];
    if (nc == ncells) break;
    ncells = nc;
  }
}
static void csearch(int *col0, int *prefix, int plen) {
  int col[NMAX]; memcpy(col, col0, sizeof(int) * cs);
  refine(col);
  int cnt[NMAX] = {0};
  for (int v = 0; v < cs; v++) cnt[col[v]]++;
  int target = -1, tsize = 99;
  for (int c = 0; c < cs; c++) if (cnt[c] > 1 && cnt[c] < tsize) { tsize = cnt[c]; target = c; }
  if (target < 0) {
    int ord[NMAX]; for (int v = 0; v < cs; v++) ord[col[v]] = v;
    Key key; memset(&key, 0, sizeof key);
    for (int j = 1; j < cs; j++) for (int i = 0; i < j; i++) if ((lup[ord[i]] >> ord[j]) & 1) kset(key, pidx(i, j));
    if (!havebest || klt(key, bestkey)) { havebest = true; bestkey = key; memcpy(bestord, ord, sizeof(int) * cs); }
    else if (keq(key, bestkey) && ngens < 64) { for (int i = 0; i < cs; i++) gens[ngens][bestord[i]] = (int8_t)ord[i]; ngens++; }
    return;
  }
  int cell[NMAX], ncell = 0;
  for (int v = 0; v < cs; v++) if (col[v] == target) cell[ncell++] = v;
  int tried[NMAX], ntried = 0;
  for (int ci = 0; ci < ncell; ci++) {
    int v = cell[ci]; bool skip = false;
    for (int k = 0; k < ntried && !skip; k++) { int w = tried[k]; if (lup[w] == lup[v] && ldn[w] == ldn[v]) skip = true; }
    if (!skip && ngens && ntried) {
      int uf[NMAX]; for (int i = 0; i < cs; i++) uf[i] = i;
      auto fnd = [&](int x) { while (uf[x] != x) x = uf[x] = uf[uf[x]]; return x; };
      for (int g = 0; g < ngens; g++) {
        bool fix = true;
        for (int k = 0; k < plen; k++) if (gens[g][prefix[k]] != prefix[k]) { fix = false; break; }
        if (!fix) continue;
        for (int i = 0; i < cs; i++) { int a = fnd(i), b = fnd(gens[g][i]); if (a != b) uf[a] = b; }
      }
      for (int k = 0; k < ntried && !skip; k++) if (fnd(tried[k]) == fnd(v)) skip = true;
    }
    if (skip) continue;
    tried[ntried++] = v;
    int c2[NMAX];
    for (int u = 0; u < cs; u++) c2[u] = (col[u] == target && u != v) ? target + 1 : col[u];
    prefix[plen] = v;
    csearch(c2, prefix, plen + 1);
  }
}
struct CanonOut { Key key; int perm[NMAX]; };
static u64 canonCalls = 0;
static CanonOut canon(const Pos &p) {
  canonCalls++;
  int n = p.n;
  int comp[NMAX]; for (int i = 0; i < n; i++) comp[i] = -1;
  int nc = 0; msk cm[NMAX];
  for (int i = 0; i < n; i++) if (comp[i] < 0) {
    msk m = 1u << i, prev = 0;
    while (m != prev) { prev = m; for (msk t = m; t; t &= t - 1) { int x = __builtin_ctz(t); m |= p.up[x] | p.dn[x]; } }
    for (msk t = m; t; t &= t - 1) comp[__builtin_ctz(t)] = nc;
    cm[nc++] = m;
  }
  struct CI { int size; Key key; int ord[NMAX]; };
  CI cis[NMAX];
  for (int c = 0; c < nc; c++) {
    int vs[NMAX], s = 0, loc[NMAX];
    for (msk t = cm[c]; t; t &= t - 1) { int x = __builtin_ctz(t); loc[x] = s; vs[s++] = x; }
    cis[c].size = s;
    if (s == 1) { memset(&cis[c].key, 0, sizeof(Key)); cis[c].ord[0] = vs[0]; continue; }
    cs = s;
    for (int i = 0; i < s; i++) {
      msk u = 0, d = 0, x = vs[i];
      for (msk t = p.up[x]; t; t &= t - 1) u |= 1u << loc[__builtin_ctz(t)];
      for (msk t = p.dn[x]; t; t &= t - 1) d |= 1u << loc[__builtin_ctz(t)];
      lup[i] = u; ldn[i] = d;
    }
    int idx[NMAX]; for (int i = 0; i < s; i++) idx[i] = i;
    auto kf = [&](int i) { return __builtin_popcount(ldn[i]) * 32 + __builtin_popcount(lup[i]); };
    sort(idx, idx + s, [&](int a, int b) { return kf(a) < kf(b); });
    int col[NMAX];
    for (int i = 0; i < s; i++) col[idx[i]] = (i > 0 && kf(idx[i]) == kf(idx[i - 1])) ? col[idx[i - 1]] : i;
    havebest = false; ngens = 0;
    int prefix[NMAX];
    csearch(col, prefix, 0);
    cis[c].key = bestkey;
    for (int i = 0; i < s; i++) cis[c].ord[i] = vs[bestord[i]];
  }
  int co[NMAX]; for (int c = 0; c < nc; c++) co[c] = c;
  sort(co, co + nc, [&](int a, int b) { if (cis[a].size != cis[b].size) return cis[a].size < cis[b].size; return klt(cis[a].key, cis[b].key); });
  CanonOut out; int pos = 0, ord[NMAX];
  for (int k = 0; k < nc; k++) { CI &ci = cis[co[k]]; for (int i = 0; i < ci.size; i++) ord[pos++] = ci.ord[i]; }
  for (int i = 0; i < n; i++) out.perm[ord[i]] = i;
  Key key; memset(&key, 0, sizeof key);
  for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) if ((p.up[ord[i]] >> ord[j]) & 1) kset(key, pidx(i, j));
  key.w[3] |= ((u64)n) << 56;  // size tag (pidx < 231 for n <= 22)
  out.key = key;
  return out;
}

// ---------------- memo table (128-bit fingerprint of the exact key) ----------------
struct Ent { u64 k0, k1; uint8_t lb, ub, pa, pb; };
static Ent *Tab; static u64 TMASK, tcount = 0, TCAP;
static inline u64 mix(u64 h) { h ^= h >> 31; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 29; h *= 0x94D049BB133111EBull; h ^= h >> 32; return h; }
static bool tableFull = false;
static Ent *lookup(const Key &kk, bool create) {
  u64 k0, k1;
  if ((kk.w[3] >> 56) <= 16) {  // exact: n <= 16 so pidx <= 119
    k0 = kk.w[0]; k1 = kk.w[1];
    // size tag into bits 120..124 of (k0,k1): n <= 16 uses pidx <= 119
    k1 |= (kk.w[3] >> 56) << 56;
  } else {
    u64 a = 0x243F6A8885A308D3ull, b = 0x13198A2E03707344ull;
    for (int i = 0; i < 4; i++) { a = mix(a ^ kk.w[i]) + 0x9E3779B97F4A7C15ull * (i + 1); b = mix(b + kk.w[i] * 0xC2B2AE3D27D4EB4Full) ^ (b >> 17); }
    k0 = a; k1 = b | (1ull << 62);  // hashed tag
  }
  k1 |= (1ull << 63);
  u64 h = mix(k0 ^ (k1 * 0x9E3779B97F4A7C15ull)) & TMASK;
  while (true) {
    Ent &e = Tab[h];
    if (e.k1 == 0) {
      if (!create) return nullptr;
      if (tcount * 10 > TCAP * 8) { tableFull = true; return nullptr; }
      e.k0 = k0; e.k1 = k1; e.lb = 0; e.ub = 255; e.pa = e.pb = 255; tcount++;
      return &e;
    }
    if (e.k0 == k0 && e.k1 == k1) return &e;
    h = (h + 1) & TMASK;
  }
}

// ---------------- search ----------------
static u64 nodes = 0, memoHits = 0, compNodes = 0;
static Ent dummyE;
struct Cand { int a, b; cnt_t mn; };
static bool solve(const Pos &p, int t);

// q must be series-indecomposable with q.n >= 2
static bool solve_ind(const Pos &p0, int t) {
  if (t <= 0) return true;
  CanonOut co = canon(p0);
  Pos q = relabel(p0, co.perm);
  Ent *E = lookup(co.key, true);
  if (!E) { dummyE.lb = 0; dummyE.ub = 255; E = &dummyE; }
  if (E->lb >= t) { memoHits++; return true; }
  if (E->ub < t) { memoHits++; return false; }
  nodes++;
  int n = q.n;
  cnt_t Nab[NMAX][NMAX];
  cnt_t e = count_pairs(q, Nab);
  int ubv = flog2(e);
  if (ubv < t) { if (ubv < E->ub) E->ub = (uint8_t)ubv; return false; }
  int rep[NMAX];
  for (int i = 0; i < n; i++) { rep[i] = i; for (int j = 0; j < i; j++) if (q.up[j] == q.up[i] && q.dn[j] == q.dn[i]) { rep[i] = j; break; } }
  Cand cand[NMAX * NMAX / 2]; int nc = 0; cnt_t bestmn = 0;
  for (int a = 0; a < n; a++) {
    for (msk m = incm(q, a) & ~((2u << a) - 1); m; m &= m - 1) {
      int b = __builtin_ctz(m);
      cnt_t x = Nab[a][b], mn = (x < e - x) ? x : e - x;
      if (mn > bestmn) bestmn = mn;
      bool ok;
      if (rep[a] == rep[b]) { ok = (rep[a] == a); if (ok) for (int c = a + 1; c < b; c++) if (rep[c] == rep[a]) { ok = false; break; } }
      else ok = (rep[a] == a && rep[b] == b);
      if (ok) cand[nc++] = {a, b, mn};
    }
  }
  int ub1 = bestmn ? 1 + flog2(bestmn) : 0;
  if (ub1 < ubv) ubv = ub1;
  if (ubv < E->ub) E->ub = (uint8_t)ubv;
  if (ubv < t) return false;
  cnt_t need = ((cnt_t)1) << (t - 1);
  stable_sort(cand, cand + nc, [](const Cand &x, const Cand &y) { return x.mn > y.mn; });
  for (int i = 0; i < nc; i++) {
    if (cand[i].mn < need) break;
    int a = cand[i].a, b = cand[i].b;
    bool ok = true;
    if (t - 1 >= 2) {
      Pos c1 = q, c2 = q;
      if (Nab[a][b] <= e - Nab[a][b]) { addrel(c1, a, b); addrel(c2, b, a); }
      else { addrel(c1, b, a); addrel(c2, a, b); }
      ok = solve(c1, t - 1) && solve(c2, t - 1);
    }
    if (ok) {
      if (t > E->lb) { E->lb = (uint8_t)t; E->pa = (uint8_t)a; E->pb = (uint8_t)b; }
      return true;
    }
  }
  if (t - 1 < E->ub) E->ub = (uint8_t)(t - 1);
  return false;
}

// bounds for an indecomposable component (memo + counting)
static void comp_bounds(const Pos &c, int &lb, int &ub) {
  CanonOut co = canon(c);
  Ent *E = lookup(co.key, false);
  lb = E ? E->lb : 0; ub = E ? E->ub : 255;
  if (ub == 255 || ub > 64) { int u = flog2(count_pairs(c, nullptr)); if (u < ub) ub = u; }
  if (lb < 1) lb = 1;  // indecomposable with n >= 2 is non-total: f >= 1
}

static bool solve(const Pos &p, int t) {
  if (t <= 0) return true;
  vector<vector<int>> comps; series(p, comps);
  if (comps.size() == 1) return solve_ind(p, t);
  compNodes++;
  vector<Pos> cp; vector<int> lb, ub;
  for (auto &c : comps) if (c.size() >= 2) { cp.push_back(induced(p, c)); int l, u; comp_bounds(cp.back(), l, u); lb.push_back(l); ub.push_back(u); }
  int k = (int)cp.size();
  while (true) {
    int sl = 0, su = 0; for (int i = 0; i < k; i++) { sl += lb[i]; su += ub[i]; }
    if (sl >= t) return true;
    if (su < t) return false;
    // refine the component with the largest requirement gap
    int best = -1, bneed = 0;
    for (int i = 0; i < k; i++) {
      if (lb[i] >= ub[i]) continue;
      int needi = t - (su - ub[i]);
      if (needi > lb[i]) { if (best < 0 || ub[i] - lb[i] > ub[best] - lb[best]) { best = i; bneed = needi; } }
    }
    if (best < 0) { for (int i = 0; i < k; i++) if (lb[i] < ub[i]) { best = i; bneed = lb[i] + 1; break; } }
    if (best < 0) return sl >= t;  // all exact
    bool r = solve_ind(cp[best], bneed);
    if (r) { if (bneed > lb[best]) lb[best] = bneed; }
    else { if (bneed - 1 < ub[best]) ub[best] = bneed - 1; }
  }
}

static int exactf(const Pos &p) {
  int t = flog2(count_pairs(p, nullptr));
  while (t > 0 && !solve(p, t)) t--;
  return t;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: gsearch3 K [tbits] [t]\n"); return 1; }
  int K = atoi(argv[1]);
  int tbits = argc > 2 ? atoi(argv[2]) : 24;
  int tforce = argc > 3 ? atoi(argv[3]) : -1;
  F = (cnt_t *)malloc(sizeof(cnt_t) << K); Bc = (cnt_t *)malloc(sizeof(cnt_t) << K);
  stampv = (uint32_t *)calloc((size_t)1 << K, 4); dsl = (uint32_t *)malloc((size_t)4 << K);
  TCAP = 1ull << tbits; TMASK = TCAP - 1; Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  Pos root; memset(&root, 0, sizeof root); root.n = K;
  cnt_t e = count_pairs(root, nullptr);
  int ub = flog2(e);
  auto t0 = chrono::steady_clock::now();
  auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  int t = tforce >= 0 ? tforce : ub;
  while (t > 0) {
    bool r = solve(root, t);
    printf("K=%d t=%d : %s  nodes=%llu compnodes=%llu memo=%llu table=%llu canon=%llu full=%d time=%.1fs\n", K, t, r ? "TRUE" : "FALSE",
           nodes, compNodes, memoHits, tcount, canonCalls, (int)tableFull, el());
    fflush(stdout);
    if (r || tforce >= 0) break;
    t--;
  }
  if (tforce < 0) printf("RESULT g(%d) = %d   floor(log2 K!) = %d\n", K, t, ub);
  return 0;
}
