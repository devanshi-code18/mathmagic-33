#!/usr/bin/env python3
"""End-to-end concrete check of the hard-first liar policy (referee's own implementation from the text):
BFS over all outcome paths (states merged as record matrices in current-order coordinates);
checks max over reachable states of t - K*u2 <= S(K)-1, where u2 = l + m, l = (t - W)/2, m = min consecutive margin.
Also reports the minimal lie count of any wrong order at each t (adversary view)."""
import sys, itertools
K = int(sys.argv[1]); T = int(sys.argv[2])
d = K - 1
PAIRS = [(i, j) for i in range(K) for j in range(i + 1, K)]
PERMS = list(itertools.permutations(range(K)))
POS = [{v: k for k, v in enumerate(pm)} for pm in PERMS]
ALL = (1 << len(PERMS)) - 1
A = {}
for u in range(K):
    for v in range(K):
        if u != v:
            m = 0
            for t, ps in enumerate(POS):
                if ps[u] < ps[v]:
                    m |= 1 << t
            A[(u, v)] = m
HM = {}
def H(X):
    if X & (X - 1) == 0:
        return 0
    r = HM.get(X)
    if r is not None:
        return r
    best = 10 ** 9
    for (u, v) in PAIRS:
        a = X & A[(u, v)]
        if a == 0 or a == X:
            continue
        val = 1 + max(H(a), H(X & ~a))
        if val < best:
            best = val
    HM[X] = best
    return best

def ext_of(R):
    m = ALL
    for (i, j) in PAIRS:
        if R[i][j] > 0: m &= A[(i, j)]
        elif R[i][j] < 0: m &= A[(j, i)]
    return m

def step(R, top_wins):
    """R: tuple of tuples, R[i][j] = net wins of position i over position j (antisymmetric), all nonzero R[i][j]>0 for i<j.
    returns new R (reindexed) after one game with the given outcome relative to current order (top_wins = upper player wins)."""
    cons = [R[i][i + 1] for i in range(d)]
    Rl = [list(r) for r in R]
    if min(cons) > 0:
        mg = min(cons)
        ties = [i for i in range(d) if cons[i] == mg]
        if len(ties) > 1:
            def hm(i):
                Rm = [list(r) for r in R]; Rm[i][i + 1] = 0; Rm[i + 1][i] = 0
                return H(ext_of(Rm))
            ties.sort(key=lambda i: (-hm(i), i))
        i = ties[0]; u, v = i, i + 1
        dlt = 1 if top_wins else -1
        Rl[u][v] += dlt; Rl[v][u] -= dlt
        assert Rl[u][v] >= 0
        return tuple(map(tuple, Rl))
    X = ext_of(R); h = H(X); ch = None
    for (u, v) in PAIRS:
        a = X & A[(u, v)]
        if a == 0 or a == X: continue
        if 1 + max(H(a), H(X & ~a)) == h:
            ch = (u, v); break
    u, v = ch
    assert R[u][v] == 0
    if top_wins:
        Rl[u][v] = 1; Rl[v][u] = -1
        return tuple(map(tuple, Rl))
    Rl[u][v] = -1; Rl[v][u] = 1
    X2 = ext_of(Rl)
    t0 = (X2 & -X2).bit_length() - 1
    newpi = PERMS[t0]  # old position names, top to bottom
    Rn = [[Rl[newpi[a]][newpi[b]] for b in range(K)] for a in range(K)]
    for i in range(K):
        for j in range(i + 1, K):
            assert Rn[i][j] >= 0
    return tuple(map(tuple, Rn))

S = H(ALL)
R0 = tuple(tuple(0 for _ in range(K)) for _ in range(K))
states = {R0}
worst = -10 ** 9
for t in range(T + 1):
    mx = -10 ** 9
    for R in states:
        W = sum(abs(R[i][j]) for (i, j) in PAIRS)
        l = (t - W) // 2
        assert (t - W) % 2 == 0
        cons = [R[i][i + 1] for i in range(d)]
        m = min(cons)
        val = t - K * (l + m)
        mx = max(mx, val)
    worst = max(worst, mx)
    print(t, len(states), 'max t-K*u2 =', mx, flush=True)
    if t == T: break
    new = set()
    for R in states:
        new.add(step(R, True)); new.add(step(R, False))
    states = new
print(f'K={K} T={T} S(K)={S}: max over all states of t-K*u2 = {worst}  (claim <= S(K)-1 = {S-1})', 'OK' if worst <= S - 1 else 'FAIL')
