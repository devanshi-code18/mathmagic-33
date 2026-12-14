// gsearch.cpp -- exact search for g(K) = max over non-redundant comparison strategies
// of the minimum leaf depth (number of comparisons until the order is total).
// f(P) >= t  iff  t == 0, or exists incomparable a,b with f(P+a<b) >= t-1 and f(P+b<a) >= t-1.
// Necessary: e(P) >= 2^t (e = number of linear extensions).
// Memo over canonical forms of posets (components + refinement + individualization).
// Build: zig c++ -O2 -std=c++17 -o gsearch gsearch.cpp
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
#include <cmath>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef uint32_t msk;
typedef unsigned __int128 cnt_t;
#define NMAX 22
struct Key { u64 w[4]; bool operator<(const Key&o) const { for(int i=3;i>=0;i--) if(w[i]!=o.w[i]) return w[i]<o.w[i]; return false; } bool operator==(const Key&o) const { return !memcmp(w,o.w,sizeof w);} };
static inline void kset(Key&k,int b){ k.w[b>>6]|=1ull<<(b&63);}

static int NN;            // number of elements
static msk FULL;
struct Pos { msk up[NMAX], dn[NMAX]; };

static inline msk incm(const Pos &p, int i) { return FULL & ~(p.up[i] | p.dn[i] | (1u << i)); }
static inline void addrel(Pos &p, int a, int b) {  // a < b
  msk U = (1u << b) | p.up[b], D = (1u << a) | p.dn[a];
  for (msk m = D; m; m &= m - 1) p.up[__builtin_ctz(m)] |= U;
  for (msk m = U; m; m &= m - 1) p.dn[__builtin_ctz(m)] |= D;
}
static inline bool istotal(const Pos &p) {
  for (int i = 0; i < NN; i++) if (incm(p, i)) return false;
  return true;
}
static Pos relabel(const Pos &p, const int *perm) {  // perm[old] = new
  Pos q; memset(&q, 0, sizeof q);
  for (int i = 0; i < NN; i++) {
    msk u = 0, d = 0;
    for (msk m = p.up[i]; m; m &= m - 1) u |= 1u << perm[__builtin_ctz(m)];
    for (msk m = p.dn[i]; m; m &= m - 1) d |= 1u << perm[__builtin_ctz(m)];
    q.up[perm[i]] = u; q.dn[perm[i]] = d;
  }
  return q;
}

// ---------------- linear extension counts ----------------
static cnt_t *F, *Bc;
static uint32_t *stampv, curstamp = 0;
static uint32_t *dsl;
static u64 nDownsetsTotal = 0;
// returns e(P); Nab[a][b] (a<b labels, incomparable) = #extensions with a before b
static cnt_t count_pairs(const Pos &p, cnt_t Nab[NMAX][NMAX]) {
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
  nDownsetsTotal += nd;
  for (int qi = nd - 1; qi >= 0; qi--) {
    msk S = dsl[qi];
    if (S == FULL) { Bc[S] = 1; continue; }
    cnt_t b = 0;
    for (msk m = FULL & ~S; m; m &= m - 1) {
      int x = __builtin_ctz(m);
      if (p.dn[x] & ~S) continue;
      b += Bc[S | (1u << x)];
    }
    Bc[S] = b;
  }
  if (Nab) {
    for (int a = 0; a < NN; a++) for (int b = 0; b < NN; b++) Nab[a][b] = 0;
    msk inc[NMAX];
    for (int a = 0; a < NN; a++) inc[a] = incm(p, a);
    for (int qi = 0; qi < nd; qi++) {
      msk S = dsl[qi];
      for (msk m = FULL & ~S; m; m &= m - 1) {
        int a = __builtin_ctz(m);
        if (p.dn[a] & ~S) continue;
        msk bm = inc[a] & ~S & ~((2u << a) - 1);  // b > a, b not yet placed
        if (!bm) continue;
        cnt_t w = F[S] * Bc[S | (1u << a)];
        for (; bm; bm &= bm - 1) Nab[a][__builtin_ctz(bm)] += w;
      }
    }
  }
  return F[FULL];
}

// ---------------- canonical form ----------------
// local component poset
static int cs;                 // component size
static msk lup[NMAX], ldn[NMAX];   // local relations
static Key bestkey; static int bestord[NMAX]; static bool havebest;
static int ngens; static int8_t gens[64][NMAX];
static u64 canonLeaves = 0;

static void refine(int *col) {
  // col[v] = start position of v's cell; refine to equitable partition
  int ncells = 0;
  { bool seen[NMAX] = {0}; for (int v = 0; v < cs; v++) if (!seen[col[v]]) { seen[col[v]] = 1; ncells++; } }
  while (ncells < cs) {
    uint8_t sig[NMAX][2 * NMAX + 1];
    for (int v = 0; v < cs; v++) {
      memset(sig[v], 0, 2 * cs + 1);
      sig[v][0] = (uint8_t)col[v];
      for (msk m = lup[v]; m; m &= m - 1) sig[v][1 + col[__builtin_ctz(m)]]++;
      for (msk m = ldn[v]; m; m &= m - 1) sig[v][1 + cs + col[__builtin_ctz(m)]]++;
    }
    int idx[NMAX]; for (int i = 0; i < cs; i++) idx[i] = i;
    int L = 2 * cs + 1;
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

static inline int pidx(int i, int j) { return j * (j - 1) / 2 + i; }  // i<j

static void csearch(int *col0, int *prefix, int plen) {
  int col[NMAX]; memcpy(col, col0, sizeof(int) * cs);
  refine(col);
  int cnt[NMAX] = {0};
  for (int v = 0; v < cs; v++) cnt[col[v]]++;
  int target = -1, tsize = 99;
  for (int c = 0; c < cs; c++) if (cnt[c] > 1 && cnt[c] < tsize) { tsize = cnt[c]; target = c; }
  if (target < 0) {
    canonLeaves++;
    int ord[NMAX];
    for (int v = 0; v < cs; v++) ord[col[v]] = v;
    Key key; memset(&key, 0, sizeof key);
    for (int j = 1; j < cs; j++) for (int i = 0; i < j; i++)
      if ((lup[ord[i]] >> ord[j]) & 1) kset(key, pidx(i, j));
    if (!havebest || key < bestkey) { havebest = true; bestkey = key; memcpy(bestord, ord, sizeof(int) * cs); }
    else if (key == bestkey && ngens < 64) {
      for (int i = 0; i < cs; i++) gens[ngens][bestord[i]] = (int8_t)ord[i];
      ngens++;
    }
    return;
  }
  int cell[NMAX], ncell = 0;
  for (int v = 0; v < cs; v++) if (col[v] == target) cell[ncell++] = v;
  int tried[NMAX], ntried = 0;
  for (int ci = 0; ci < ncell; ci++) {
    int v = cell[ci];
    bool skip = false;
    for (int k = 0; k < ntried && !skip; k++) {
      int w = tried[k];
      if (lup[w] == lup[v] && ldn[w] == ldn[v]) skip = true;
    }
    if (!skip && ngens && ntried) {
      // orbits of subgroup generated by gens fixing prefix pointwise
      int uf[NMAX]; for (int i = 0; i < cs; i++) uf[i] = i;
      function<int(int)> fnd = [&](int x) { while (uf[x] != x) x = uf[x] = uf[uf[x]]; return x; };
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
  // components of comparability graph
  int comp[NMAX]; for (int i = 0; i < NN; i++) comp[i] = -1;
  int nc = 0; msk cm[NMAX];
  for (int i = 0; i < NN; i++) if (comp[i] < 0) {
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
    // initial coloring by (|dn|, |up|)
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
  sort(co, co + nc, [&](int a, int b) { if (cis[a].size != cis[b].size) return cis[a].size < cis[b].size; return cis[a].key < cis[b].key; });
  CanonOut out; int pos = 0;
  int ord[NMAX];
  for (int k = 0; k < nc; k++) { CI &ci = cis[co[k]]; for (int i = 0; i < ci.size; i++) ord[pos++] = ci.ord[i]; }
  for (int i = 0; i < NN; i++) out.perm[ord[i]] = i;
  Key key; memset(&key, 0, sizeof key);
  for (int j = 1; j < NN; j++) for (int i = 0; i < j; i++)
    if ((p.up[ord[i]] >> ord[j]) & 1) kset(key, pidx(i, j));
  out.key = key;
  return out;
}

// ---------------- memo table ----------------
struct Ent { u64 k0, k1; uint8_t lb, ub, pa, pb; };
static Ent *Tab; static u64 TMASK, tcount = 0, TCAP;
static inline u64 mix(u64 h) { h ^= h >> 31; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 29; h *= 0x94D049BB133111EBull; h ^= h >> 32; return h; }
static inline u128 hash128(const Key &k) {
  u64 a = 0x243F6A8885A308D3ull, b = 0x13198A2E03707344ull;
  for (int i = 0; i < 4; i++) { a = mix(a ^ k.w[i]) + 0x9E3779B97F4A7C15ull * (i + 1); b = mix(b + k.w[i] * 0xC2B2AE3D27D4EB4Full) ^ (b >> 17); }
  return ((u128)a << 64) | b;
}
static inline u64 hkey(u128 k) { return mix((u64)k ^ ((u64)(k >> 64) * 0x9E3779B97F4A7C15ull)); }
static bool tableFull = false;
static Ent *lookup(const Key &kk, bool create) {
  u128 key = hash128(kk);
  u64 k0 = (u64)key, k1 = (u64)(key >> 64) | (1ull << 63);
  u64 h = hkey(key) & TMASK;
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

static inline int flog2(cnt_t x) { u64 hi = (u64)(x >> 64); return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((u64)x); }

// ---------------- search ----------------
static u64 nodes = 0, memoHits = 0;
static Ent dummy;
static int tryOrder = 0;  // 0: most balanced first

struct Cand { int a, b; cnt_t mn; };


// ---------------- series decomposition (Theorem A) ----------------
static int DECOMP = 0; static u64 decompCalls = 0;
static int series_comps(const Pos &q, msk *out) {
  int ord[NMAX]; for (int i = 0; i < NN; i++) ord[i] = i;
  sort(ord, ord + NN, [&](int a, int b) { return __builtin_popcount(q.dn[a]) < __builtin_popcount(q.dn[b]); });
  msk S = 0, C = 0; int nc = 0;
  for (int k = 0; k < NN; k++) {
    S |= 1u << ord[k]; C |= 1u << ord[k];
    msk rest = FULL & ~S; bool cut = true;
    if (rest) { for (msk m = S; m; m &= m - 1) { int x = __builtin_ctz(m); if ((q.up[x] & rest) != rest) { cut = false; break; } } }
    if (cut) { out[nc++] = C; C = 0; }
  }
  return nc;
}
// C (+) chain: keep the relations inside C, all other elements form a chain above C
static Pos pad_component(const Pos &q, msk C) {
  Pos r; memset(&r, 0, sizeof r);
  msk rest = FULL & ~C;
  int others[NMAX], no = 0; for (msk m = rest; m; m &= m - 1) others[no++] = __builtin_ctz(m);
  for (msk m = C; m; m &= m - 1) { int x = __builtin_ctz(m); r.up[x] = (q.up[x] & C) | rest; r.dn[x] = q.dn[x] & C; }
  for (int i = 0; i < no; i++) {
    msk u = 0, d = C; for (int j = 0; j < no; j++) { if (j > i) u |= 1u << others[j]; if (j < i) d |= 1u << others[j]; }
    r.up[others[i]] = u; r.dn[others[i]] = d;
  }
  return r;
}
static bool solve(const Pos &p0, int t);
static int exactf_cap(const Pos &p, int cap) {
  cnt_t e = count_pairs(p, nullptr);
  int t = flog2(e); if (t > cap) t = cap;
  while (t > 0 && !solve(p, t)) t--;
  return t;
}

static bool solve(const Pos &p0, int t) {
  if (t <= 0) return true;
  if (DECOMP) {
    msk cm[NMAX]; int nc = series_comps(p0, cm);
    int nt = 0, big = -1, bigsz = 0; msk nontriv[NMAX];
    for (int i = 0; i < nc; i++) if (__builtin_popcount(cm[i]) >= 2) { nontriv[nt] = cm[i]; if (__builtin_popcount(cm[i]) > bigsz) { bigsz = __builtin_popcount(cm[i]); big = nt; } nt++; }
    if (nt == 0) return false;
    if (!(nt == 1 && cm[0] == nontriv[0])) {
      decompCalls++;
      int need = t;
      for (int i = 0; i < nt; i++) if (i != big) {
        Pos Q = pad_component(p0, nontriv[i]);
        need -= exactf_cap(Q, need);
        if (need <= 0) return true;
      }
      return solve(pad_component(p0, nontriv[big]), need);
    }
  }
  CanonOut co = canon(p0);
  Pos q = relabel(p0, co.perm);
  Ent *E = lookup(co.key, true);
  if (!E) { dummy.lb = 0; dummy.ub = 255; E = &dummy; }
  if (E->lb >= t) { memoHits++; return true; }
  if (E->ub < t) { memoHits++; return false; }
  nodes++;
  cnt_t Nab[NMAX][NMAX];
  cnt_t e = count_pairs(q, Nab);
  int ubv = e ? flog2(e) : 0;
  if (ubv < t) { E->ub = min<int>(E->ub, ubv); return false; }
  // candidates: incomparable pairs, twin-class representatives
  int rep[NMAX];
  for (int i = 0; i < NN; i++) { rep[i] = i; for (int j = 0; j < i; j++) if (q.up[j] == q.up[i] && q.dn[j] == q.dn[i]) { rep[i] = j; break; } }
  Cand cand[NMAX * NMAX / 2]; int nc = 0; cnt_t bestmn = 0;
  for (int a = 0; a < NN; a++) {
    msk m = incm(q, a) & ~((2u << a) - 1);
    for (; m; m &= m - 1) {
      int b = __builtin_ctz(m);
      cnt_t x = Nab[a][b], mn = (x < e - x) ? x : e - x;
      if (mn > bestmn) bestmn = mn;
      // twin pruning
      bool ok;
      if (rep[a] == rep[b]) {  // same twin class: keep only the two smallest
        ok = (rep[a] == a || true);
        // a<b; keep iff a is rep and b is the next member of class after a
        ok = (rep[a] == a);
        if (ok) { for (int c = a + 1; c < b; c++) if (rep[c] == rep[a]) { ok = false; break; } }
      } else ok = (rep[a] == a && rep[b] == b);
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
      // smaller side first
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

// exact f(P) via memo-assisted search, given known bounds
static int exactf(const Pos &p) {
  cnt_t e = count_pairs(p, nullptr);
  int t = flog2(e);
  while (t > 0 && !solve(p, t)) t--;
  return t;
}

// ---------------- certificates ----------------
static string posstr(const Pos &q) {
  string s; char buf[8];
  for (int i = 0; i < NN; i++) { snprintf(buf, sizeof buf, "%x", q.up[i]); if (i) s += ","; s += buf; }
  return s;
}
static string permstr(const int *perm) {
  string s; for (int i = 0; i < NN; i++) { s += "0123456789abcdefghijklmnopqrstuv"[perm[i]]; } return s;
}
static string ROOTPERMFILE = "/dev/null";
struct KT { Key k; int t; bool operator<(const KT &o) const { return k < o.k || (k == o.k && t < o.t); } };

// positive: entries "P id t poset a b c1 perm1 c2 perm2" ; c = -1 if t-1 <= 1
static void dump_pos(const Pos &root, int t, FILE *out) {
  map<KT, int> id; vector<pair<Pos, int>> todo;
  CanonOut co = canon(root);
  Pos q = relabel(root, co.perm);
  id[{co.key, t}] = 0; todo.push_back({q, t});
  { FILE *pf = fopen(ROOTPERMFILE.c_str(), "w"); if (pf) { fprintf(pf, "%s\n", permstr(co.perm).c_str()); fclose(pf); } }
  fprintf(out, "K %d ROOT %d T %d\n", NN, 0, t);
  for (size_t i = 0; i < todo.size(); i++) {
    Pos p = todo[i].first; int tt = todo[i].second;
    CanonOut cp = canon(p);
    Ent *E = lookup(cp.key, false);
    int a = -1, b = -1;
    if (E && E->lb >= tt && E->pa < NN && E->pb < NN) { a = E->pa; b = E->pb; }
    else {
      cnt_t Nab[NMAX][NMAX]; cnt_t e = count_pairs(p, Nab);
      vector<Cand> cs;
      for (int x = 0; x < NN; x++) for (msk m = incm(p, x) & ~((2u << x) - 1); m; m &= m - 1) {
        int y = __builtin_ctz(m); cnt_t v = Nab[x][y]; cs.push_back({x, y, v < e - v ? v : e - v}); }
      stable_sort(cs.begin(), cs.end(), [](const Cand &u, const Cand &v) { return u.mn > v.mn; });
      for (auto &c : cs) {
        if (tt - 1 <= 1) { if (tt - 1 == 0 || c.mn >= 2) { a = c.a; b = c.b; break; } continue; }
        if (c.mn < (((cnt_t)1) << (tt - 1))) break;
        Pos c1 = p, c2 = p; addrel(c1, c.a, c.b); addrel(c2, c.b, c.a);
        if (solve(c1, tt - 1) && solve(c2, tt - 1)) { a = c.a; b = c.b; break; }
      }
    }
    if (a < 0) { fprintf(stderr, "dump_pos: missing success\n"); exit(2); }
    Pos c[2] = {p, p}; addrel(c[0], a, b); addrel(c[1], b, a);
    string line = "P " + to_string(i) + " " + to_string(tt) + " " + posstr(p) + " " + to_string(a) + " " + to_string(b);
    for (int k = 0; k < 2; k++) {
      if (tt - 1 <= 1) { line += " -1 -"; continue; }
      CanonOut cc = canon(c[k]);
      KT kt{cc.key, tt - 1};
      auto it = id.find(kt); int cid;
      if (it == id.end()) { cid = (int)todo.size(); id[kt] = cid; todo.push_back({relabel(c[k], cc.perm), tt - 1}); }
      else cid = it->second;
      line += " " + to_string(cid) + " " + permstr(cc.perm);
    }
    fprintf(out, "%s\n", line.c_str());
  }
  fprintf(stderr, "dump_pos: %zu entries\n", todo.size());
}

// negative: "N id t poset" then items per incomparable pair: "a:b:C" (count) or "a:b:d:cid:perm" (d=0: child a<b, d=1: b<a)
// or "E id t poset" meaning e(P) < 2^t.  claim: f(P) < t.
static void dump_neg(const Pos &root, int t, FILE *out) {
  map<KT, int> id; vector<pair<Pos, int>> todo;
  CanonOut co = canon(root);
  Pos q = relabel(root, co.perm);
  id[{co.key, t}] = 0; todo.push_back({q, t});
  fprintf(out, "K %d ROOT %d T %d\n", NN, 0, t);
  for (size_t i = 0; i < todo.size(); i++) {
    Pos p = todo[i].first; int tt = todo[i].second;
    cnt_t Nab[NMAX][NMAX];
    cnt_t e = count_pairs(p, Nab);
    if (e < (((cnt_t)1) << tt)) { fprintf(out, "E %zu %d %s\n", i, tt, posstr(p).c_str()); continue; }
    string line = "N " + to_string(i) + " " + to_string(tt) + " " + posstr(p);
    cnt_t need = ((cnt_t)1) << (tt - 1);
    for (int a = 0; a < NN; a++) for (msk m = incm(p, a) & ~((2u << a) - 1); m; m &= m - 1) {
      int b = __builtin_ctz(m);
      cnt_t x = Nab[a][b];
      line += " " + to_string(a) + ":" + to_string(b) + ":";
      if (min(x, e - x) < need) { line += "C"; continue; }
      Pos c[2] = {p, p}; addrel(c[0], a, b); addrel(c[1], b, a);
      int pick = -1; CanonOut cc[2]; bool ref[2] = {false, false};
      for (int k = 0; k < 2; k++) {
        cc[k] = canon(c[k]);
        Ent *E = lookup(cc[k].key, false);
        ref[k] = (E && E->ub < tt - 1);
      }
      // prefer a refuted child already in the certificate, then the smaller refuted child
      for (int k = 0; k < 2 && pick < 0; k++) if (ref[k] && id.count(KT{cc[k].key, tt - 1})) pick = k;
      if (pick < 0) {
        int sm = (x <= e - x) ? 0 : 1;
        if (ref[sm]) pick = sm; else if (ref[1 - sm]) pick = 1 - sm;
      }
      if (pick < 0) {
        int order[2] = {x <= e - x ? 0 : 1, x <= e - x ? 1 : 0};
        for (int kk = 0; kk < 2 && pick < 0; kk++) { int k = order[kk]; if (!solve(c[k], tt - 1)) pick = k; }
      }
      if (pick < 0) { fprintf(stderr, "dump_neg: pair not refuted!\n"); exit(3); }
      KT kt{cc[pick].key, tt - 1};
      auto it = id.find(kt); int cid;
      if (it == id.end()) { cid = (int)todo.size(); id[kt] = cid; todo.push_back({relabel(c[pick], cc[pick].perm), tt - 1}); }
      else cid = it->second;
      line += to_string(pick) + ":" + to_string(cid) + ":" + permstr(cc[pick].perm);
    }
    fprintf(out, "%s\n", line.c_str());
  }
  fprintf(stderr, "dump_neg: %zu entries\n", todo.size());
}

static int poset_mode(int argc, char **argv) {
  // gbig -P n tbits fam a b   : fam = merge (chains a,b) | ins (chain a + b free) | rel "0<1,2<3"
  NN = atoi(argv[2]); FULL = (1u << NN) - 1;
  F = (cnt_t *)malloc(sizeof(cnt_t) << NN); Bc = (cnt_t *)malloc(sizeof(cnt_t) << NN);
  stampv = (uint32_t *)calloc((size_t)1 << NN, 4); dsl = (uint32_t *)malloc((size_t)4 << NN);
  int tbits = atoi(argv[3]); TCAP = 1ull << tbits; TMASK = TCAP - 1; Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  Pos p; memset(&p, 0, sizeof p);
  string fam = argv[4];
  if (fam == "merge" || fam == "ins") {
    int a = atoi(argv[5]), b = atoi(argv[6]);
    for (int i = 0; i + 1 < a; i++) addrel(p, i, i + 1);
    if (fam == "merge") for (int i = a; i + 1 < a + b; i++) addrel(p, i, i + 1);
  } else {
    string r = argv[5]; size_t pos = 0;
    while (pos < r.size()) { int x, y, k; if (sscanf(r.c_str() + pos, "%d<%d%n", &x, &y, &k) != 2) break; addrel(p, x, y); pos += k; if (pos < r.size() && r[pos] == ',') pos++; }
  }
  cnt_t e = count_pairs(p, nullptr);
  int f = exactf(p);
  double l2 = 0; { long double x = (long double)e; l2 = (double)(logl(x) / logl(2.0L)); }
  printf("%s n=%d e=%.0f log2e=%.4f floor=%d f=%d loss=%.4f nodes=%llu\n", fam.c_str(), NN, (double)e, l2, flog2(e), f, l2 - f, nodes);
  return 0;
}


static int solve_mode(int argc, char **argv) {
  // qsearch -S n tbits t rel "0<1,..." [certprefix]
  NN = atoi(argv[2]); FULL = (1u << NN) - 1;
  F = (cnt_t *)malloc(sizeof(cnt_t) << NN); Bc = (cnt_t *)malloc(sizeof(cnt_t) << NN);
  stampv = (uint32_t *)calloc((size_t)1 << NN, 4); dsl = (uint32_t *)malloc((size_t)4 << NN);
  int tbits = atoi(argv[3]); TCAP = 1ull << tbits; TMASK = TCAP - 1; Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  int t = atoi(argv[4]);
  if (getenv("DECOMP")) DECOMP = 1;
  Pos p; memset(&p, 0, sizeof p);
  string r = argv[6]; size_t pos = 0;
  while (pos < r.size()) { int x, y, k; if (sscanf(r.c_str() + pos, "%d<%d%n", &x, &y, &k) != 2) break; addrel(p, x, y); pos += k; if (pos < r.size() && r[pos] == ',') pos++; }
  auto t0 = chrono::steady_clock::now();
  cnt_t e = count_pairs(p, nullptr);
  bool ok = solve(p, t);
  double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  printf("SOLVE n=%d e=%.0f t=%d : %s nodes=%llu table=%llu full=%d time=%.1fs\n", NN, (double)e, t, ok ? "TRUE" : "FALSE", nodes, tcount, (int)tableFull, el);
  fflush(stdout);
  if (argc > 7) {
    ROOTPERMFILE = string(argv[7]) + ".rootperm";
    string fn = string(argv[7]) + (ok ? ".pos" : ".neg");
    FILE *out = fopen(fn.c_str(), "w");
    if (ok) dump_pos(p, t, out); else dump_neg(p, t, out);
    fclose(out);
  }
  return 0;
}

static int moves_mode(int argc, char **argv) {
  // qsearch -M n tbits rel "0<1,..."  : f(P) and, for each incomparable pair, f of both children
  NN = atoi(argv[2]); FULL = (1u << NN) - 1;
  F = (cnt_t *)malloc(sizeof(cnt_t) << NN); Bc = (cnt_t *)malloc(sizeof(cnt_t) << NN);
  stampv = (uint32_t *)calloc((size_t)1 << NN, 4); dsl = (uint32_t *)malloc((size_t)4 << NN);
  int tbits = atoi(argv[3]); TCAP = 1ull << tbits; TMASK = TCAP - 1; Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  Pos p; memset(&p, 0, sizeof p);
  string r = argv[5]; size_t pos = 0;
  while (pos < r.size()) { int x, y, k; if (sscanf(r.c_str() + pos, "%d<%d%n", &x, &y, &k) != 2) break; addrel(p, x, y); pos += k; if (pos < r.size() && r[pos] == ',') pos++; }
  cnt_t Nab[NMAX][NMAX];
  cnt_t e = count_pairs(p, Nab);
  int f = exactf(p);
  printf("e=%.0f f=%d\n", (double)e, f);
  for (int a = 0; a < NN; a++) for (msk m = incm(p, a) & ~((2u << a) - 1); m; m &= m - 1) {
    int b = __builtin_ctz(m);
    Pos c1 = p, c2 = p; addrel(c1, a, b); addrel(c2, b, a);
    int f1 = exactf(c1), f2 = exactf(c2);
    double r1 = (double)Nab[a][b] / (double)e;
    printf("%d<%d: r=%.4f f=%d | %d>%d: f=%d  min=%d%s\n", a, b, r1, f1, a, b, f2, min(f1,f2), min(f1,f2)+1==f ? "  OPT" : "");
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "-M")) return moves_mode(argc, argv);
  if (argc > 1 && !strcmp(argv[1], "-S")) return solve_mode(argc, argv);
  if (argc > 1 && !strcmp(argv[1], "-P")) return poset_mode(argc, argv);
  if (argc < 2) { fprintf(stderr, "usage: gsearch K [tbits=24] [t] [certprefix]\n"); return 1; }
  NN = atoi(argv[1]); if (NN > NMAX) { fprintf(stderr, "n too big\n"); return 1; } FULL = (1u << NN) - 1;
  F = (cnt_t *)malloc(sizeof(cnt_t) << NN); Bc = (cnt_t *)malloc(sizeof(cnt_t) << NN);
  stampv = (uint32_t *)calloc((size_t)1 << NN, 4); dsl = (uint32_t *)malloc((size_t)4 << NN);
  int tbits = argc > 2 ? atoi(argv[2]) : 24;
  int tforce = argc > 3 ? atoi(argv[3]) : -1;
  const char *cert = argc > 4 ? argv[4] : nullptr;
  TCAP = 1ull << tbits; TMASK = TCAP - 1;
  Tab = (Ent *)calloc(TCAP, sizeof(Ent));
  if (!Tab) { fprintf(stderr, "alloc fail\n"); return 1; }
  Pos root; memset(&root, 0, sizeof root);
  cnt_t e = count_pairs(root, nullptr);
  int ub = flog2(e);
  auto t0 = chrono::steady_clock::now();
  auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  if (tforce >= 0) {
    bool r = solve(root, tforce);
    printf("K=%d e=%.6g t=%d : f>=t is %s  nodes=%llu memo=%llu table=%llu canon=%llu leaves=%llu full=%d time=%.1fs\n",
           NN, (double)e, tforce, r ? "TRUE" : "FALSE", nodes, memoHits, tcount, canonCalls, canonLeaves, (int)tableFull, el());
    fflush(stdout);
    if (cert) {
      string fn = string(cert) + (r ? ".pos" : ".neg");
      FILE *out = fopen(fn.c_str(), "w");
      if (r) dump_pos(root, tforce, out); else dump_neg(root, tforce, out);
      fclose(out);
    }
    return 0;
  }
  int t = ub;
  while (t > 0) {
    bool r = solve(root, t);
    printf("K=%d e=%.6g t=%d : %s  nodes=%llu table=%llu time=%.1fs\n", NN, (double)e, t, r ? "TRUE" : "FALSE", nodes, tcount, el());
    fflush(stdout);
    if (r) break;
    t--;
  }
  printf("RESULT g(%d) = %d   floor(log2 K!) = %d  canon=%llu leaves=%llu full=%d\n", NN, t, ub, canonCalls, canonLeaves, (int)tableFull);
  if (cert) {
    string fn = string(cert) + ".pos"; FILE *out = fopen(fn.c_str(), "w"); dump_pos(root, t, out); fclose(out);
    if (t < ub) { fn = string(cert) + ".neg"; out = fopen(fn.c_str(), "w"); dump_neg(root, t + 1, out); fclose(out); }
  }
  return 0;
}
