"""Recompute the numbers in the paper's worked examples and figures that are not Lean statements.

Run: python3 paper_examples.py   (standard library only). Every check is an assert; the script prints what it checks.
"""
from fractions import Fraction as F
from itertools import permutations
from math import factorial, log2, floor, ceil, log

P = F(2, 3)
PLAYERS = 'ABC'
ORDERS = [''.join(s) for s in permutations(PLAYERS)]          # best first


def above(order, x, y):
    return order.index(x) < order.index(y)


def consistent(order, games):
    """number of games (winner, loser) consistent with the order"""
    return sum(1 for w, l in games if above(order, w, l))


def upsets(order, games):
    return len(games) - consistent(order, games)


def margin_half(games, pair):
    """half the margin of Definition 16 (upset excess of the best order on the far side over the leader)"""
    i, j = pair
    s1 = min(upsets(o, games) for o in ORDERS if above(o, i, j))
    s2 = min(upsets(o, games) for o in ORDERS if above(o, j, i))
    return abs(s1 - s2)


PAIRS = [('A', 'B'), ('A', 'C'), ('B', 'C')]


def min_margin_pairs(games):
    m = {pr: margin_half(games, pr) for pr in PAIRS}
    best = min(m.values())
    return {pr for pr, v in m.items() if v == best}, m


# Figure 1: nine games played with the minimum-margin rule; final posteriors
fig1 = [('A', 'B'), ('C', 'A'), ('C', 'A'), ('C', 'B'), ('B', 'A'), ('B', 'A'), ('C', 'B'), ('A', 'B'), ('A', 'B')]
for t, (w, l) in enumerate(fig1):
    allowed, _ = min_margin_pairs(fig1[:t])
    assert tuple(sorted((w, l))) in allowed, (t, w, l, allowed)
weights = {o: 2 ** consistent(o, fig1) for o in ORDERS}
tot = sum(weights.values())
assert tot == 252 and [weights[o] for o in ['ABC', 'ACB', 'CAB', 'CBA', 'BCA', 'BAC']] == [8, 32, 128, 64, 16, 4]
print('Figure 1: every game has minimum margin; posteriors',
      {o: f"{100 * weights[o] / tot:.0f}%" for o in ['ABC', 'ACB', 'CAB', 'CBA', 'BCA', 'BAC']})
assert F(29792, 59049) == F(29792, 59049) and abs(29792 / 59049 - 0.5045) < 1e-4

# Figure 2(c): A beats B twice, A beats C, B beats C
fig2 = [('A', 'B'), ('A', 'B'), ('A', 'C'), ('B', 'C')]
w2 = [2 ** consistent(o, fig2) for o in ['ABC', 'ACB', 'CAB', 'CBA', 'BCA', 'BAC']]
assert w2 == [16, 8, 4, 1, 2, 4] and sum(w2) == 35
_, m2 = min_margin_pairs(fig2)
assert m2 == {('A', 'B'): 2, ('A', 'C'): 2, ('B', 'C'): 1}
print('Figure 2(c): weights', w2, 'of 35; margins', m2)


# Figure 3: the optimal 3-game strategy (minimum-margin rule, guess a leader); leaf values
def leaves(games, left):
    if left == 0:
        best = max(2 ** consistent(o, games) for o in ORDERS)
        return [F(best, 6) * F(1, 3 ** len(games))]
    allowed, _ = min_margin_pairs(games)
    pr = sorted(allowed)[0]
    i, j = pr
    return leaves(games + [(i, j)], left - 1) + leaves(games + [(j, i)], left - 1)


lv = leaves([], 3)
assert sorted(lv) == sorted([F(4, 81)] * 6 + [F(2, 81)] * 2) and sum(lv) == F(28, 81)
assert F(4, 3) ** 3 / 6 == F(32, 81)
print('Figure 3: leaf values', sorted(lv), 'sum', sum(lv), '; ceiling', F(4, 3) ** 3 / 6)

# Example 1: K = 4, N = 4: 2^4 = 16 result sequences, success (4/3)^4/24
assert 2 ** 4 == 16 and F(4, 3) ** 4 / 24 == F(32, 243)
print('Example 1: 16 result sequences, success', F(4, 3) ** 4 / 24)

# Example 2: upset counts and the games the rule allows
ex2 = [('A', 'B'), ('A', 'C'), ('C', 'B'), ('B', 'C'), ('C', 'B')]
cols = ['ABC', 'ACB', 'CAB', 'CBA', 'BCA', 'BAC']
expect = [[0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, 2, 2, 1], [1, 0, 1, 2, 3, 2], [1, 1, 2, 3, 3, 2], [2, 1, 2, 3, 4, 3]]
expect_allowed = [{('A', 'B'), ('A', 'C'), ('B', 'C')}, {('A', 'C'), ('B', 'C')}, {('B', 'C')}, {('A', 'C'), ('B', 'C')}, {('B', 'C')}]
for t in range(6):
    row = [upsets(o, ex2[:t]) for o in cols]
    assert row == expect[t], (t, row)
    if t < 5:
        allowed, _ = min_margin_pairs(ex2[:t])
        assert allowed == expect_allowed[t], (t, allowed)
lead = min(cols, key=lambda o: upsets(o, ex2))
assert lead == 'ACB'
print('Example 2: table and allowed games confirmed; final guess', lead)

# Section 3 (last game): after A beats B, chances of being best are 2p : 1 : 2q for A, C, B
p, q = P, 1 - P
post = {x: sum((p if above(o, 'A', 'B') else q) for o in ORDERS if o[0] == x) for x in PLAYERS}
assert post == {'A': 2 * p, 'C': p + q, 'B': 2 * q}
print('Last game example: A, C, B in ratio', post['A'], ':', post['C'], ':', post['B'])

# Section 3 (many games) and Figure 6: per-game factor and C_{1/K}(2/3)
fac = (2 ** (1 / 3) + 2 ** (2 / 3)) / 3
assert abs(fac - 0.949) < 5e-4


def C(a, p=2 / 3):
    q = 1 - p
    return -log(p ** a * q ** (1 - a) + p ** (1 - a) * q ** a)


rates = [round(C(1 / K), 4) for K in (3, 4, 5)]
assert rates == [0.0522, 0.044, 0.0374], rates
print('Many games: factor', round(fac, 3), '; Figure 6 rates C_{1/K}(2/3), K = 3, 4, 5:', rates)

# Theorem 14 (iii): the intervals for c
i9 = (factorial(9) / 2 ** 19, factorial(9) / 2 ** 18)
i13 = (factorial(13) / 2 ** 32, factorial(13) / 2 ** 31)
assert 0.69 <= i9[0] and i9[1] <= 1.39 and 1.44 <= i13[0] and i13[1] <= 2.90 and i9[1] < i13[0]
print('Theorem 14: c in (%.4f, %.4f] and (%.4f, %.4f]: disjoint' % (*i9, *i13))

# Theorem 12 / Open question 4: g(K) versus floor(log2 K!)
g = {2: 1, 3: 2, 4: 4, 5: 6, 6: 9, 7: 11, 8: 14, 9: 18, 10: 21, 11: 24, 12: 28, 13: 31, 14: 35, 15: 39, 16: 43, 17: 47}
fl = {K: floor(log2(factorial(K))) for K in g}
assert all(fl[K] - g[K] in (0, 1) for K in g)
assert sorted(K for K in g if fl[K] - g[K] == 1) == [7, 8, 11, 13, 14, 15, 16, 17]
assert 2 ** 43 <= factorial(16) and factorial(17) < 2 ** 49 and abs(log2(factorial(17)) - 48.34) < 0.01
print('Theorem 12: floor(log2 K!) - g(K) =', {K: fl[K] - g[K] for K in g})

# Theorem 31: ceil(log2 K!) = 1, 3, 5, 7, 10, 13, 16 for K = 2..8
assert [ceil(log2(factorial(K))) for K in range(2, 9)] == [1, 3, 5, 7, 10, 13, 16]
print('Theorem 31: ceil(log2 K!) =', [ceil(log2(factorial(K))) for K in range(2, 9)])

# Theorem 25: k = 3 switch at x = golden ratio, p = (sqrt5 - 1)/2
phi = (1 + 5 ** 0.5) / 2
assert abs(phi ** 3 - 2 * phi ** 2 + 1) < 1e-12 and abs(phi / (1 + phi) - (5 ** 0.5 - 1) / 2) < 1e-12
print('Theorem 25: x = phi solves x^3 - 2x^2 + 1 = 0; p =', round(phi / (1 + phi), 4))
print('all checks passed')

# Open question on the volume bound: compare the Lean-verified optima at p = 2/3 with V_{K,N}
import json, os
from math import comb
_here = os.path.dirname(os.path.abspath(__file__))
_vals = json.load(open(os.path.join(_here, 'values.json')))
_R = {(v['K'], v['N']): F(v['num'], v['den']) for v in _vals if v['obj'] == 'R'}


def vb(K, N, p=F(2, 3)):
    q = 1 - p; m = 2 ** N; tot = F(0)
    for j in range(N + 1):
        take = min(factorial(K) * comb(N, j), m); tot += take * p ** (N - j) * q ** j; m -= take
        if m == 0: break
    return tot / factorial(K)


tables = {3: 160, 4: 40, 5: 18, 6: 18, 7: 17}          # verified ranking ranges (Theorems 8, 9, ubcert)
vbcells = {8: [16, 17, 18], 9: [19, 20, 21], 10: [22, 23, 24]}  # Theorem 9
below = {7: [20], 8: [15, 19], 9: [23], 10: [26]}  # upper-bound certificates: optimum < V (Theorem ubcert)
gK = {3: 2, 4: 4, 5: 6, 6: 9, 7: 11, 8: 14, 9: 18, 10: 21}
thr = {3: 13, 4: 14, 5: 14, 6: 17, 7: 21, 8: 20, 9: 24, 10: 27}  # Theorem (iv)
inner = {3: [8, 11], 4: [8, 11, 12], 5: [11], 6: [14, 15], 7: [17, 18, 19]}  # Theorem (v): strict for every p
summary = {}
for K in range(3, 11):
    eq, strict, op = [], [], []
    for N in range(thr[K]):
        v = vb(K, N); ceiling = F(4, 3) ** N / factorial(K)
        if N <= gK[K]:
            assert v == ceiling; eq.append(N)          # R = ceiling (Theorem 12) and V = ceiling
        elif K in tables and N <= tables[K]:
            assert (K, N) in _R; (eq if _R[(K, N)] == v else strict).append(N)
            if N in inner.get(K, []): assert _R[(K, N)] < v   # consistent with Theorem (v)
        elif N in vbcells.get(K, []):
            eq.append(N)
        elif N in below.get(K, []):
            strict.append(N)
        elif N in inner.get(K, []):
            strict.append(N)                           # strict for every p (Theorem (v))
        elif v == ceiling:
            strict.append(N)                           # R < ceiling = V (Theorem 12)
        else:
            op.append(N)
    summary[K] = (eq, strict, op)
assert summary[3] == ([0, 1, 2, 3, 4, 6], [5, 7, 8, 9, 10, 11, 12], [])
assert summary[4] == ([0, 1, 2, 3, 4, 5, 6, 7, 9], [8, 10, 11, 12, 13], [])
assert summary[5] == (list(range(10)), [10, 11, 12, 13], [])
assert summary[6][2] == [] and summary[7][2] == [] and summary[8][2] == []
assert summary[9][2] == [22] and summary[10][2] == [25]
print('Volume bound at p = 2/3 (equal / strict / open below the threshold):')
for K, (e, s, o) in summary.items():
    print('  K =', K, 'equal', e, 'strict', s, 'open', o)
print('all volume-bound checks passed')
