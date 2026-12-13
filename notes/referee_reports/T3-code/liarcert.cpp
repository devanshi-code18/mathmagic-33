// Referee's own C++ verifier for T3's hard-first liar certificates (any K <= 8).
// Posets as 64-bit closure matrices (bit u*8+v = "u above v"); extension counts by subset DP;
// optimal noiseless depth H by memoized bounded-depth search with counting bound.
// Policy implemented from the LIAR_PROOF.md text (same interpretation as the referee's Python verifier,
// which reproduced T3's reachable sets for K=3..7).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int K, d, L;
int PIDX[8][8]; vector<pair<int,int>> PAIRS;

static inline bool rel(u64 R, int u, int v) { return (R >> (u*8+v)) & 1; }
u64 closeR(u64 R) { // transitive closure (Floyd-Warshall on bits)
  for (int k = 0; k < K; k++) for (int i = 0; i < K; i++) if (rel(R,i,k)) for (int j = 0; j < K; j++) if (rel(R,k,j)) R |= 1ULL << (i*8+j);
  return R;
}
unordered_map<u64, long long> EXT;
long long ext(u64 R) {
  auto it = EXT.find(R); if (it != EXT.end()) return it->second;
  int pred[8] = {0}; // pred[v] = bitmask of u above v
  for (int u = 0; u < K; u++) for (int v = 0; v < K; v++) if (rel(R,u,v)) pred[v] |= 1 << u;
  vector<long long> f(1 << K, 0); f[0] = 1;
  for (int S = 0; S < (1 << K); S++) if (f[S]) for (int v = 0; v < K; v++) if (!(S >> v & 1) && (pred[v] & ~S) == 0) f[S | 1 << v] += f[S];
  long long r = f[(1 << K) - 1]; EXT[R] = r; return r;
}
struct Memo { signed char lo = -1, hi = 127; }; // sortable(k) false for k<=lo, true for k>=hi
unordered_map<u64, Memo> MEMO;
bool sortable(u64 R, int k) {
  long long e = ext(R);
  if (e <= 1) return true;
  if (k < 63 && e > (1LL << k)) return false;
  Memo& m0 = MEMO[R];
  if (k <= m0.lo) return false; if (k >= m0.hi) return true;
  // candidate pairs sorted by balance
  vector<tuple<long long,u64,u64>> cand;
  for (auto& pr : PAIRS) { int u = pr.first, v = pr.second; if (rel(R,u,v) || rel(R,v,u)) continue;
    u64 R1 = closeR(R | 1ULL << (u*8+v)), R2 = closeR(R | 1ULL << (v*8+u)); long long e1 = ext(R1), e2 = ext(R2);
    if (k - 1 < 63 && (e1 > (1LL << (k-1)) || e2 > (1LL << (k-1)))) continue;
    cand.emplace_back(max(e1, e2), R1, R2); }
  sort(cand.begin(), cand.end(), [](auto&a, auto&b){ return get<0>(a) < get<0>(b); });
  bool ok = false;
  for (auto& c : cand) { if (sortable(get<1>(c), k-1) && sortable(get<2>(c), k-1)) { ok = true; break; } }
  Memo& m = MEMO[R]; if (ok) m.hi = min<int>(m.hi, k); else m.lo = max<int>(m.lo, k);
  return ok;
}
int H(u64 R) { long long e = ext(R); int h = 0; while ((1LL << h) < e) h++; while (!sortable(R, h)) h++; return h; }

// direct signs as 64-bit matrix in current coords (u above v, u<v when consistent with identity pi)
// zero phase: returns map terminal mask -> set of c
void zero_phase(u64 Q, int c, map<u64, set<int>>& out) {
  u64 R = closeR(Q);
  if (ext(R) == 1) {
    u64 m = 0;
    for (int u = 0; u < K; u++) for (int v = 0; v < K; v++) if (rel(Q,u,v)) { if (!(u < v)) { fprintf(stderr, "pi not identity at end\n"); exit(2);} m |= 1ULL << PIDX[u][v]; }
    out[m].insert(c); return;
  }
  int h = H(R); int cu = -1, cv = -1;
  for (auto& pr : PAIRS) { int u = pr.first, v = pr.second; if (rel(R,u,v) || rel(R,v,u)) continue;
    u64 R1 = closeR(R | 1ULL << (u*8+v)), R2 = closeR(R | 1ULL << (v*8+u));
    if (sortable(R1, h-1) && sortable(R2, h-1)) { cu = u; cv = v; break; } }
  if (cu < 0) { fprintf(stderr, "no optimal pair\n"); exit(3); }
  zero_phase(Q | 1ULL << (cu*8+cv), c+1, out);           // confirming: keep pi
  u64 Q2 = Q | 1ULL << (cv*8+cu); u64 R2 = closeR(Q2);     // contrary: lex-first extension, reindex
  int pred[8] = {0}; for (int a = 0; a < K; a++) for (int b = 0; b < K; b++) if (rel(R2,a,b)) pred[b] |= 1 << a;
  int placed = 0, newpos[8];
  for (int k = 0; k < K; k++) { for (int v = 0; v < K; v++) if (!(placed >> v & 1) && (pred[v] & ~placed) == 0) { newpos[v] = k; placed |= 1 << v; break; } }
  u64 Q3 = 0; for (int a = 0; a < K; a++) for (int b = 0; b < K; b++) if (rel(Q2,a,b)) Q3 |= 1ULL << (newpos[a]*8+newpos[b]);
  zero_phase(Q3, c+1, out);
}
u64 mask_to_Q(u64 m) { u64 Q = 0; for (int t = 0; t < L; t++) if (m >> t & 1) Q |= 1ULL << (PAIRS[t].first*8 + PAIRS[t].second); return Q; }

int main(int argc, char** argv) {
  K = atoi(argv[1]); d = K - 1; L = K*(K-1)/2; const char* certf = argc > 2 ? argv[2] : nullptr;
  for (int i = 0; i < K; i++) for (int j = i+1; j < K; j++) { PIDX[i][j] = PAIRS.size(); PAIRS.push_back({i,j}); }
  // load labels (format: {"K":..,"labels":[[m,g],...]})
  unordered_map<u64,int> lab; int maxlab = INT_MIN;
  if (certf) { FILE* f = fopen(certf, "r"); string s; char buf[1<<16]; size_t n; while ((n = fread(buf,1,sizeof buf,f)) > 0) s.append(buf, n); fclose(f);
    size_t p = s.find("\"labels\""); p = s.find('[', p) + 1;
    while (true) { size_t a = s.find('[', p); if (a == string::npos) break; size_t b = s.find(']', a); if (b == string::npos) break;
      long long m, g; if (sscanf(s.c_str() + a + 1, "%lld , %lld", &m, &g) != 2) break; lab[(u64)m] = (int)g; maxlab = max(maxlab, (int)g); p = b + 1; } }
  fprintf(stderr, "loaded %zu labels, max %d\n", lab.size(), maxlab);
  map<u64, set<int>> init; zero_phase(0, 0, init);
  printf("K=%d H(empty)=%d initial masks=%zu\n", K, H(0), init.size());
  unordered_set<u64> seen; vector<u64> todo; long long ninq = 0, viol = 0, missing = 0, cmax = 0;
  bool initok = true;
  for (auto& kv : init) { u64 m = kv.first; int sz = __builtin_popcountll(m); if (kv.second.size() != 1 || *kv.second.begin() != sz) { printf("init c mismatch\n"); }
    ninq++; if (certf) { auto it = lab.find(m); if (it == lab.end()) { missing++; initok = false; } else if (it->second < sz) { viol++; initok = false; } }
    if (seen.insert(m).second) todo.push_back(m); }
  size_t head = 0;
  while (head < todo.size()) {
    u64 m = todo[head++]; u64 P = mask_to_Q(m); int szP = __builtin_popcountll(m);
    int hcut[8]; for (int i = 0; i < d; i++) { if (!rel(P,i,i+1)) { printf("not positive mask\n"); return 4; } hcut[i] = H(closeR(P & ~(1ULL << (i*8+i+1)))); }
    vector<int> ord(d); iota(ord.begin(), ord.end(), 0); stable_sort(ord.begin(), ord.end(), [&](int a, int b){ return hcut[a] > hcut[b]; });
    int rank[8]; for (int r = 0; r < d; r++) rank[ord[r]] = r;
    for (int i = 0; i < d; i++) {
      map<u64, set<int>> out; zero_phase(P & ~(1ULL << (i*8+i+1)), 0, out);
      for (auto& kv : out) { u64 m2 = kv.first; if (kv.second.size() != 1) { printf("c not unique\n"); return 5; }
        int c = *kv.second.begin(); if (c != __builtin_popcountll(m2) - szP + 1) { printf("c formula fails\n"); return 6; }
        cmax = max<long long>(cmax, c); ninq++; int w = rank[i] - d + c;
        if (certf) { auto a = lab.find(m), b = lab.find(m2); if (a == lab.end() || b == lab.end()) missing++; else if (b->second < a->second + w) viol++; }
        if (seen.insert(m2).second) todo.push_back(m2); }
    }
    if (head % 100000 == 0) { fprintf(stderr, "processed %zu / %zu (memo %zu)\n", head, todo.size(), MEMO.size()); }
  }
  printf("reachable positive-entry masks=%zu inequalities=%lld max zero-phase length=%lld\n", seen.size(), ninq, cmax);
  if (certf) {
    size_t notmine = 0; for (auto& kv : lab) if (!seen.count(kv.first)) notmine++;
    printf("cert labels=%zu max label=%d | same reachable set: %s (T3-only %zu) | missing=%lld violations=%lld initial ok=%d\n",
      lab.size(), maxlab, (notmine == 0 && lab.size() == seen.size()) ? "yes" : "no", notmine, missing, viol, (int)initok);
  }
  return 0;
}
