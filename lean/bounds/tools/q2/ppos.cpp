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
#include <thread>
#include <atomic>
#include <random>
#include <unistd.h>
#include <cmath>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef uint32_t msk;
typedef unsigned long long cnt_t;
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
static thread_local cnt_t *F, *Bc;
static thread_local uint32_t *stampv, curstamp = 0;
static thread_local uint32_t *dsl;
static thread_local u64 nDownsetsTotal = 0;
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
static thread_local int cs;
static thread_local msk lup[NMAX], ldn[NMAX];
static thread_local Key bestkey; static thread_local int bestord[NMAX]; static thread_local bool havebest;
static thread_local int ngens; static thread_local int8_t gens[64][NMAX];
static thread_local u64 canonLeaves = 0;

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
static thread_local u64 canonCalls = 0;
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

// ---------------- shared memo table: 64B buckets of 8 x 8-byte entries (52-bit fp | lb:6 | ub:6) ----------------
// lb/ub stored with ub = 63 meaning unknown. Negative-search only (no pair stored).
struct alignas(64) Bucket { u64 e[8]; };
static Bucket *Tab; static u64 NB, BMASK; static std::atomic<u64> tcount{0}, replaced{0};
static std::atomic_flag *locks; static const u64 NLOCK = 1 << 20;
static inline u64 mix(u64 h) { h ^= h >> 31; h *= 0xBF58476D1CE4E5B9ull; h ^= h >> 29; h *= 0x94D049BB133111EBull; h ^= h >> 32; return h; }
static const u64 FPMASK = ~0xFFFull;
static u64 SEED = 0;
static inline void fp(const Key &kk, u64 &bidx, u64 &f) {
  u64 a = 0x243F6A8885A308D3ull ^ SEED, b = 0x13198A2E03707344ull ^ (SEED * 0x9E3779B97F4A7C15ull);
  for (int i = 0; i < 4; i++) { a = mix(a ^ kk.w[i]) + 0x9E3779B97F4A7C15ull * (i + 1); b = mix(b + kk.w[i] * 0xC2B2AE3D27D4EB4Full) ^ (b >> 17); }
  bidx = a % NB; f = b & FPMASK; if (!f) f = 1ull << 12;
}
struct Lk { u64 i; Lk(u64 b) : i(b & (NLOCK - 1)) { while (locks[i].test_and_set(std::memory_order_acquire)) ; } ~Lk() { locks[i].clear(std::memory_order_release); } };
static inline int E_lb(u64 x) { return (int)((x >> 6) & 63); }
static inline int E_ub(u64 x) { return (int)(x & 63); }
static inline int prio(u64 x) { int u = E_ub(x) == 63 ? 0 : E_ub(x); int l = E_lb(x); return l > u ? l : u; }
static bool tget(u64 bi, u64 f, int &lb, int &ub, int &pa, int &pb) {
  Lk L(bi); u64 *B = Tab[bi].e;
  for (int i = 0; i < 8; i++) if (B[i] && (B[i] & FPMASK) == f) { lb = E_lb(B[i]); ub = E_ub(B[i]); if (ub == 63) ub = 255; pa = pb = 255; return true; }
  return false;
}
static void tput(u64 bi, u64 f, int newlb, int pa, int pb, int newub) {
  if (newub > 62) newub = 63;
  Lk L(bi); u64 *B = Tab[bi].e; int idx = -1;
  for (int i = 0; i < 8; i++) if (B[i] && (B[i] & FPMASK) == f) { idx = i; break; }
  if (idx < 0) {
    for (int i = 0; i < 8; i++) if (!B[i]) { idx = i; tcount++; break; }
    if (idx < 0) {
      int np = newlb > (newub == 63 ? 0 : newub) ? newlb : (newub == 63 ? 0 : newub);
      int mi = 0; for (int i = 1; i < 8; i++) if (prio(B[i]) < prio(B[mi])) mi = i;
      if (prio(B[mi]) > np) return;
      idx = mi; replaced++;
    }
    B[idx] = f | (0ull << 6) | 63ull;
  }
  int lb = E_lb(B[idx]), ub = E_ub(B[idx]);
  if (newlb > lb) lb = newlb;
  if (newub < ub) ub = newub;
  B[idx] = f | ((u64)lb << 6) | (u64)ub;
}
static inline int flog2(cnt_t x) { return 63 - __builtin_clzll(x); }

// ---------------- search ----------------
static std::atomic<bool> STOP{false};
static Pos ROOT; static bool REUSE = false; static int WIDTH = 0; static string ROOTPERMFILE = "/dev/null";
static bool POSMODE = false;
static thread_local u64 nodes = 0, memoHits = 0;
static thread_local std::mt19937_64 rng;
static thread_local int tid = 0;
static std::atomic<u64> gnodes{0};
struct Cand { int a, b; cnt_t mn; u64 r; };
// returns 1 true, 0 false, -1 aborted
static int solve(const Pos &p0, int t) {
  if (t <= 0) return 1;
  if (STOP.load(std::memory_order_relaxed)) return -1;
  CanonOut co = canon(p0);
  Pos q = relabel(p0, co.perm);
  u64 k0, k1; fp(co.key, k0, k1);  // k0 = bucket, k1 = fingerprint
  int lb = 0, ub = 255, pa, pb;
  if (tget(k0, k1, lb, ub, pa, pb)) {
    if (lb >= t) { memoHits++; return 1; }
    if (ub < t) { memoHits++; return 0; }
  }
  if ((++nodes & 1023) == 0) gnodes += 1024;
  cnt_t Nab[NMAX][NMAX];
  cnt_t e = count_pairs(q, Nab);
  int ubv = flog2(e);
  if (ubv < t) { tput(k0, k1, 0, 255, 255, ubv); return 0; }
  int rep[NMAX];
  for (int i = 0; i < NN; i++) { rep[i] = i; for (int j = 0; j < i; j++) if (q.up[j] == q.up[i] && q.dn[j] == q.dn[i]) { rep[i] = j; break; } }
  Cand cand[NMAX * NMAX / 2]; int nc = 0; cnt_t bestmn = 0;
  for (int a = 0; a < NN; a++) {
    msk m = incm(q, a) & ~((2u << a) - 1);
    for (; m; m &= m - 1) {
      int b = __builtin_ctz(m);
      cnt_t x = Nab[a][b], mn = (x < e - x) ? x : e - x;
      if (mn > bestmn) bestmn = mn;
      bool ok;
      if (rep[a] == rep[b]) { ok = (rep[a] == a); if (ok) for (int c = a + 1; c < b; c++) if (rep[c] == rep[a]) { ok = false; break; } }
      else ok = (rep[a] == a && rep[b] == b);
      if (ok) cand[nc++] = {a, b, mn, tid ? rng() : 0};
    }
  }
  int ub1 = bestmn ? 1 + flog2(bestmn) : 0;
  if (ub1 < ubv) ubv = ub1;
  if (ubv < t) { tput(k0, k1, 0, 255, 255, ubv); return 0; }
  cnt_t need = ((cnt_t)1) << (t - 1);
  // thread 0: most balanced first; others: random order among candidates
  stable_sort(cand, cand + nc, [](const Cand &x, const Cand &y) { return x.mn > y.mn; });
  int nv = 0; while (nv < nc && cand[nv].mn >= need) nv++;
  int off = (tid && nv > 1 && !POSMODE) ? (int)(rng() % nv) : 0;
  int lim = nv;
  if (POSMODE && WIDTH > 0 && lim > WIDTH) lim = WIDTH;
  if (POSMODE && WIDTH > 0 && tid && nv > 1) {  // thread diversity: shuffle among the top 2*WIDTH
    int top = nv < 2 * WIDTH ? nv : 2 * WIDTH;
    for (int z = top - 1; z > 0; z--) { int y = (int)(rng() % (z + 1)); std::swap(cand[z], cand[y]); }
  }
  for (int ii = 0; ii < lim; ii++) {
    int i = (ii + off) % nv;
    int a = cand[i].a, b = cand[i].b;
    int ok = 1;
    if (t - 1 >= 2) {
      Pos c1 = q, c2 = q;
      bool aFirst = (Nab[a][b] <= e - Nab[a][b]);
      if (POSMODE && tid && (rng() & 1)) aFirst = !aFirst;
      if (aFirst) { addrel(c1, a, b); addrel(c2, b, a); } else { addrel(c1, b, a); addrel(c2, a, b); }
      ok = solve(c1, t - 1);
      if (ok < 0) return -1;
      if (ok) { ok = solve(c2, t - 1); if (ok < 0) return -1; }
    }
    if (ok) { tput(k0, k1, t, a, b, 255); return 1; }
  }
  tput(k0, k1, 0, 255, 255, t - 1);
  return 0;
}


// ---------------- certificate dump (single thread, re-derives moves from the table) ----------------
static string posstr(const Pos &q) {
  string s; char buf[8];
  for (int i = 0; i < NN; i++) { snprintf(buf, sizeof buf, "%x", q.up[i]); if (i) s += ","; s += buf; }
  return s;
}
static string permstr(const int *perm) {
  string s; for (int i = 0; i < NN; i++) { s += "0123456789abcdefghijklmnopqrstuv"[perm[i]]; } return s;
}
struct KT { Key k; int t; bool operator<(const KT &o) const { return k < o.k || (k == o.k && t < o.t); } };
static void dump_pos(const Pos &root, int t, FILE *out) {
  STOP = false;
  map<KT, int> id; vector<pair<Pos, int>> todo;
  CanonOut co = canon(root);
  Pos q0 = relabel(root, co.perm);
  id[{co.key, t}] = 0; todo.push_back({q0, t});
  { FILE *pf = fopen(ROOTPERMFILE.c_str(), "w"); if (pf) { fprintf(pf, "%s\n", permstr(co.perm).c_str()); fclose(pf); } }
  fprintf(out, "K %d ROOT %d T %d\n", NN, 0, t);
  for (size_t i = 0; i < todo.size(); i++) {
    Pos p = todo[i].first; int tt = todo[i].second;
    cnt_t Nab[NMAX][NMAX];
    cnt_t e = count_pairs(p, Nab);
    vector<Cand> cs;
    for (int a = 0; a < NN; a++) for (msk m = incm(p, a) & ~((2u << a) - 1); m; m &= m - 1) {
      int b = __builtin_ctz(m); cnt_t x = Nab[a][b]; cs.push_back({a, b, x < e - x ? x : e - x, 0}); }
    stable_sort(cs.begin(), cs.end(), [](const Cand &x, const Cand &y) { return x.mn > y.mn; });
    cnt_t need = ((cnt_t)1) << (tt - 1);
    int A = -1, B = -1;
    if (tt - 1 <= 1) {
      for (auto &c : cs) { if (tt - 1 == 0 || c.mn >= 2) { A = c.a; B = c.b; break; } }
    } else {
      // pass -1: prefer a proven move whose children are already certificate entries (reuse)
      if (REUSE) {
        int bestScore = -1;
        for (auto &c : cs) {
          if (c.mn < need) break;
          Pos c1 = p, c2 = p; addrel(c1, c.a, c.b); addrel(c2, c.b, c.a);
          CanonOut x1 = canon(c1), x2 = canon(c2);
          int sc = (int)id.count(KT{x1.key, tt - 1}) + (int)id.count(KT{x2.key, tt - 1});
          if (sc <= bestScore) continue;
          int lb1 = 0, ub1 = 255, lb2 = 0, ub2 = 255, pa, pb; u64 k0, k1;
          fp(x1.key, k0, k1); bool h1 = tget(k0, k1, lb1, ub1, pa, pb);
          fp(x2.key, k0, k1); bool h2 = tget(k0, k1, lb2, ub2, pa, pb);
          bool in1 = id.count(KT{x1.key, tt - 1}), in2 = id.count(KT{x2.key, tt - 1});
          if ((in1 || (h1 && lb1 >= tt - 1)) && (in2 || (h2 && lb2 >= tt - 1))) { bestScore = sc; A = c.a; B = c.b; if (sc == 2) break; }
        }
      }
      // first pass: children already proven in table; second pass: search
      for (int pass = 0; pass < 2 && A < 0; pass++) for (auto &c : cs) {
        if (c.mn < need) break;
        Pos c1 = p, c2 = p; addrel(c1, c.a, c.b); addrel(c2, c.b, c.a);
        bool ok;
        if (pass == 0) {
          int lb1 = 0, ub1 = 255, lb2 = 0, ub2 = 255, pa, pb; u64 k0, k1;
          CanonOut x1 = canon(c1); fp(x1.key, k0, k1); bool h1 = tget(k0, k1, lb1, ub1, pa, pb);
          CanonOut x2 = canon(c2); fp(x2.key, k0, k1); bool h2 = tget(k0, k1, lb2, ub2, pa, pb);
          ok = h1 && h2 && lb1 >= tt - 1 && lb2 >= tt - 1;
        } else ok = solve(c1, tt - 1) == 1 && solve(c2, tt - 1) == 1;
        if (ok) { A = c.a; B = c.b; break; }
      }
    }
    if (A < 0) { fprintf(stderr, "dump_pos: no move found at entry %zu t=%d\n", i, tt); exit(2); }
    Pos c[2] = {p, p}; addrel(c[0], A, B); addrel(c[1], B, A);
    string line = "P " + to_string(i) + " " + to_string(tt) + " " + posstr(p) + " " + to_string(A) + " " + to_string(B);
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
    if ((i & 0xFFFFF) == 0) { fprintf(stderr, "dump %zu / %zu\n", i, todo.size()); }
  }
  fprintf(stderr, "dump_pos: %zu entries\n", todo.size());
}

static void alloc_scratch() {
  F = (cnt_t *)malloc(sizeof(cnt_t) << NN); Bc = (cnt_t *)malloc(sizeof(cnt_t) << NN);
  stampv = (uint32_t *)calloc((size_t)1 << NN, 4); dsl = (uint32_t *)malloc((size_t)4 << NN);
}
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: gpar3 K bucketbits(64B buckets of 8) t threads\n"); return 1; }
  NN = atoi(argv[1]); if (NN > 22) { fprintf(stderr, "n <= 22\n"); return 1; } FULL = (1u << NN) - 1;
  int bbits = atoi(argv[2]), t = atoi(argv[3]), nth = atoi(argv[4]);
  if (getenv("POSMODE")) POSMODE = true;
  if (getenv("REUSE")) REUSE = true;
  if (getenv("WIDTH")) WIDTH = atoi(getenv("WIDTH"));
  memset(&ROOT, 0, sizeof ROOT);
  if (argc > 5) { string r = argv[5]; size_t pos = 0;
    while (pos < r.size()) { int x, y, k; if (sscanf(r.c_str() + pos, "%d<%d%n", &x, &y, &k) != 2) break; addrel(ROOT, x, y); pos += k; if (pos < r.size() && r[pos] == ',') pos++; } }
  if (getenv("SEED")) SEED = strtoull(getenv("SEED"), 0, 10);
  NB = (bbits < 64) ? (1ull << bbits) : ((u64)bbits << 20); BMASK = NB - 1;  // bbits >= 64: count in units of 2^20 buckets
  Tab = (Bucket *)aligned_alloc(64, NB * sizeof(Bucket)); if (Tab) memset(Tab, 0, NB * sizeof(Bucket));
  locks = new std::atomic_flag[NLOCK]; for (u64 i = 0; i < NLOCK; i++) locks[i].clear();
  if (!Tab) { fprintf(stderr, "alloc fail\n"); return 1; }
  auto t0 = chrono::steady_clock::now();
  auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  std::atomic<int> result{-1};
  vector<std::thread> th;
  for (int i = 0; i < nth; i++) th.emplace_back([&, i]() {
    tid = i; rng.seed(0x1234567ull * (i + 1)); alloc_scratch();
    Pos root = ROOT;
    int r = solve(root, t);
    if (r >= 0) { int exp = -1; result.compare_exchange_strong(exp, r); STOP = true; }
  });
  while (result.load() < 0) {
    for (int k = 0; k < 600 && result.load() < 0; k++) usleep(100000);
    printf("[%.0fs] nodes~%llu entries=%llu replaced=%llu\n", el(), (unsigned long long)gnodes.load(), (unsigned long long)tcount.load(), (unsigned long long)replaced.load());
    fflush(stdout);
  }
  for (auto &x : th) x.join();
  if (result.load() == 1 && argc > 6) { tid = 0; ROOTPERMFILE = string(argv[6]) + ".rootperm"; alloc_scratch(); FILE *out = fopen((string(argv[6]) + ".pos").c_str(), "w"); dump_pos(ROOT, t, out); fclose(out); }
  printf("K=%d t=%d : f>=t is %s  nodes~%llu entries=%llu replaced=%llu threads=%d time=%.1fs\n", NN, t, result.load() ? "TRUE" : "FALSE",
         (unsigned long long)gnodes.load(), (unsigned long long)tcount.load(), (unsigned long long)replaced.load(), nth, el());
  return 0;
}
