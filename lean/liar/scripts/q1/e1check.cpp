// Independent e=1 checker for liar sorting (Math Magic #33, Q1).
// Mode "sim": end-to-end simulation of the e=1 strategy (Ford-Johnson sort, verify adjacent
//   pairs in decreasing deletion depth, then optimal noiseless sort of the remaining extensions)
//   against every true order and every single-lie position; checks correctness and game count.
// Mode "robust": per leaf of Ford-Johnson, checks F(leaf) <= S - depth.
// Deletion depths: linear extensions enumerated by DFS on the transitive closure, decision depth
// by memoized minimax over pair queries (no two-chain shortcut).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned long long u64;
static int K;

struct Oracle {
    const int *rank;      // rank[x] = 0 best
    long lie_at;          // index of the lying game (-1 none)
    long games = 0;
    // returns true if x is better than y
    bool better(int x, int y) {
        bool t = rank[x] < rank[y];
        if (games == lie_at) t = !t;
        games++;
        return t;
    }
};

// Comparison log: (winner, loser) as reported.
struct Log { vector<pair<int,int>> rel; };

// Ford-Johnson, returns list best-first.
static vector<int> fj(const vector<int>& xs, Oracle& o, Log& lg) {
    int n = xs.size();
    if (n <= 1) return xs;
    vector<pair<int,int>> prs; // (big, small)
    for (int i = 0; i + 1 < n; i += 2) {
        int a = xs[i], b = xs[i+1];
        if (o.better(a, b)) { prs.push_back({a, b}); lg.rel.push_back({a, b}); }
        else { prs.push_back({b, a}); lg.rel.push_back({b, a}); }
    }
    int strag = (n % 2) ? xs[n-1] : -1;
    vector<int> bigs; for (auto& p : prs) bigs.push_back(p.first);
    map<int,int> partner; for (auto& p : prs) partner[p.first] = p.second;
    vector<int> sb = fj(bigs, o, lg);           // best-first
    // chain kept best-first; pend[i] is partner of the i-th smallest big
    vector<int> asc(sb.rbegin(), sb.rend());    // worst-first bigs
    vector<int> pend, bound;
    for (int b : asc) { pend.push_back(partner[b]); bound.push_back(b); }
    if (strag >= 0) { pend.push_back(strag); bound.push_back(-1); }
    vector<int> chain = sb;                     // best-first
    chain.push_back(pend[0]);                   // below the smallest big, known
    int m = pend.size();
    vector<long> t = {1, 3};
    while (t.back() < m) t.push_back(t.back() + 2 * t[t.size()-2]);
    long prev = 1;
    for (size_t k = 1; k < t.size(); k++) {
        long hi = min<long>(t[k], m);
        for (long i = hi; i > prev; i--) {
            int x = pend[i-1], bd = bound[i-1];
            // candidate slots: positions strictly below bd in best-first chain
            int top = 0;
            if (bd >= 0) top = find(chain.begin(), chain.end(), bd) - chain.begin() + 1;
            int lo = top, hi2 = chain.size(); // insert index in [lo, hi2]
            while (lo < hi2) {
                int mid = (lo + hi2) / 2;
                // compare with chain[mid]; if x better, it goes at or above mid
                if (o.better(x, chain[mid])) { lg.rel.push_back({x, chain[mid]}); hi2 = mid; }
                else { lg.rel.push_back({chain[mid], x}); lo = mid + 1; }
            }
            chain.insert(chain.begin() + lo, x);
        }
        prev = hi;
        if (hi == m) break;
    }
    return chain;
}

// ---------- decision depth over sets of linear extensions ----------
struct VecHash { size_t operator()(const vector<u64>& v) const { u64 h = 1469598103934665603ULL; for (u64 x : v) { h ^= x; h *= 1099511628211ULL; h ^= h >> 29; } return h; } };
static u64 enc(const vector<int>& order) { u64 r = 0; for (int i = 0; i < (int)order.size(); i++) r |= (u64)order[i] << (4*i); return r; }
static int posin(u64 e, int x) { for (int i = 0; i < K; i++) if ((int)((e >> (4*i)) & 15) == x) return i; return -1; }

static int depth_rec(vector<u64>& s, unordered_map<vector<u64>,int,VecHash>& memo) {
    if (s.size() <= 1) return 0;
    auto it = memo.find(s); if (it != memo.end()) return it->second;
    int lower = 0; while ((1ULL << lower) < s.size()) lower++;
    int best = 1000;
    vector<vector<int>> pos(s.size(), vector<int>(K));
    for (size_t i = 0; i < s.size(); i++) for (int j = 0; j < K; j++) pos[i][(s[i] >> (4*j)) & 15] = j;
    vector<tuple<size_t,int,int>> cand;
    for (int a = 0; a < K; a++) for (int b = a+1; b < K; b++) {
        size_t na = 0; for (size_t i = 0; i < s.size(); i++) if (pos[i][a] < pos[i][b]) na++;
        if (na == 0 || na == s.size()) continue;
        cand.push_back({max(na, s.size()-na), a, b});
    }
    sort(cand.begin(), cand.end());
    for (auto& [mx, a, b] : cand) {
        int lb = 1; { int l = 0; while ((1ULL << l) < mx) l++; lb += l; }
        if (lb >= best) continue;
        vector<u64> A, B;
        for (size_t i = 0; i < s.size(); i++) (pos[i][a] < pos[i][b] ? A : B).push_back(s[i]);
        int v = 1 + max(depth_rec(A, memo), depth_rec(B, memo));
        if (v < best) best = v;
        if (best == lower) break;
    }
    memo[s] = best;
    return best;
}

// best query for a set (for playing): returns (a,b) achieving depth
static pair<int,int> best_query(vector<u64>& s, unordered_map<vector<u64>,int,VecHash>& memo) {
    int d = depth_rec(s, memo);
    vector<vector<int>> pos(s.size(), vector<int>(K));
    for (size_t i = 0; i < s.size(); i++) for (int j = 0; j < K; j++) pos[i][(s[i] >> (4*j)) & 15] = j;
    for (int a = 0; a < K; a++) for (int b = a+1; b < K; b++) {
        vector<u64> A, B;
        for (size_t i = 0; i < s.size(); i++) (pos[i][a] < pos[i][b] ? A : B).push_back(s[i]);
        if (A.empty() || B.empty()) continue;
        if (1 + max(depth_rec(A, memo), depth_rec(B, memo)) == d) return {a, b};
    }
    abort();
}

// all linear extensions (best-first) of relation set rel (u above v), over K elements
static vector<u64> extensions(const vector<pair<int,int>>& rel) {
    vector<unsigned> above(K, 0); // above[v] = set of u that must be above v (closure)
    for (auto& [u, v] : rel) above[v] |= 1u << u;
    for (int it = 0; it < K; it++) for (int v = 0; v < K; v++) for (int u = 0; u < K; u++) if (above[v] >> u & 1) above[v] |= above[u];
    vector<u64> out; vector<int> cur;
    function<void(unsigned)> dfs = [&](unsigned placed) {
        if ((int)cur.size() == K) { out.push_back(enc(cur)); return; }
        for (int x = 0; x < K; x++) if (!(placed >> x & 1) && (above[x] & ~placed) == 0) {
            cur.push_back(x); dfs(placed | 1u << x); cur.pop_back();
        }
    };
    dfs(0);
    sort(out.begin(), out.end());
    return out;
}

int main(int argc, char** argv) {
    K = atoi(argv[1]);
    string mode = argv[2];
    int threads = argc > 3 ? atoi(argv[3]) : 16;
    vector<int> base(K); iota(base.begin(), base.end(), 0);
    // S = worst FJ depth
    vector<vector<int>> perms; { vector<int> p = base; do perms.push_back(p); while (next_permutation(p.begin(), p.end())); }
    long nperm = perms.size();
    long S = 0;
    for (long pi = 0; pi < nperm; pi++) { Oracle o{perms[pi].data(), -1}; Log lg; fj(base, o, lg); S = max(S, o.games); }
    printf("K=%d FJ worst depth S=%ld perms=%ld mode=%s\n", K, S, nperm, mode.c_str()); fflush(stdout);
    long bad = 0, maxgames = 0, checked = 0;
    map<int,long> fhist;
    omp_set_num_threads(threads);
    #pragma omp parallel
    {
        unordered_map<vector<u64>,int,VecHash> memo;
        long lbad = 0, lmax = 0, lchecked = 0; map<int,long> lh;
        #pragma omp for schedule(dynamic, 256)
        for (long pi = 0; pi < nperm; pi++) {
            const int* rank = perms[pi].data();
            vector<int> truth(K); for (int x = 0; x < K; x++) truth[rank[x]] = x;
            u64 truthenc = enc(truth);
            long nl = (mode == "sim") ? S + K + 2 : 0;
            for (long lie = -1; lie < nl; lie++) {
                Oracle o{rank, lie}; Log lg;
                vector<int> pi_ord = fj(base, o, lg);          // best-first
                long ell = o.games;
                // deletion depths
                vector<int> h(K-1);
                vector<vector<pair<int,int>>> relw(K-1);
                for (int c = 1; c < K; c++) {
                    int a = pi_ord[c-1], b = pi_ord[c];
                    for (auto& r : lg.rel) if (!((r.first == a && r.second == b) || (r.first == b && r.second == a))) relw[c-1].push_back(r);
                    vector<u64> E = extensions(relw[c-1]);
                    h[c-1] = depth_rec(E, memo);
                }
                vector<int> idx(K-1); iota(idx.begin(), idx.end(), 0);
                stable_sort(idx.begin(), idx.end(), [&](int x, int y) { return h[x] > h[y]; });
                if (mode == "robust") {
                    int F = INT_MIN; for (int j = 0; j < K-1; j++) F = max(F, h[idx[j]] + j - (K-1));
                    lh[F]++;
                    if (F > S - ell) lbad++;
                    lchecked++;
                    continue;
                }
                // verification phase
                u64 out = enc(pi_ord); bool done = false;
                for (int j = 0; j < K-1 && !done; j++) {
                    int c = idx[j] + 1; int a = pi_ord[c-1], b = pi_ord[c];
                    if (!o.better(a, b)) {
                        // disagreement: noiseless optimal sort of extensions of relw
                        vector<u64> E = extensions(relw[c-1]);
                        while (E.size() > 1) {
                            auto [x, y] = best_query(E, memo);
                            bool xb = o.better(x, y);
                            vector<u64> keep;
                            for (u64 e : E) if ((posin(e, x) < posin(e, y)) == xb) keep.push_back(e);
                            E = keep;
                        }
                        if (E.empty()) { out = ~0ULL; } else out = E[0];
                        done = true;
                    }
                }
                lchecked++;
                if (out != truthenc) lbad++;
                if (o.games > lmax) lmax = o.games;
                if (lie >= o.games) break; // later lie positions never happen on this path
            }
        }
        #pragma omp critical
        { bad += lbad; maxgames = max(maxgames, lmax); checked += lchecked; for (auto& [f, n] : lh) fhist[f] += n; }
    }
    if (mode == "robust") {
        printf("robust: leaves=%ld violations(F > S-depth)=%ld  F-hist:", checked, bad);
        for (auto& [f, n] : fhist) printf(" %d:%ld", f, n);
        printf("\n");
    } else {
        printf("sim: runs=%ld wrong outputs=%ld max games=%ld (target K+S=%ld) => %s\n", checked, bad, maxgames, K + S,
               (bad == 0 && maxgames <= K + S) ? "N_K(1) <= K+S VERIFIED" : "FAILED");
    }
}
