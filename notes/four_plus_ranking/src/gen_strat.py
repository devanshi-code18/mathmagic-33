# gen_strat.py K N a1:b1 [a2:b2 ...] out : write an explicit strategy file (M1's replay format) that is
# lexicographically optimal for the listed ratios (optimal at ratio 1, and among those best at ratio 2, ...).
# Moves are chosen per raw state (r, d) using the truncated-landscape DP of landdp.py.
import sys, itertools
from landdp import Solver
K = int(sys.argv[1]); N = int(sys.argv[2]); ratios = [tuple(map(int, x.split(':'))) for x in sys.argv[3:-1]]; out = sys.argv[-1]
sys.setrecursionlimit(100000)
S = Solver(K, ratios); P = len(S.pairs)
def landscape(d, r):
    Ss = [sum(S.sig[s][m] * d[m] for m in range(P)) for s in range(S.NO)]; mx = max(Ss)
    return tuple(((mx - x) // 2 if (mx - x) // 2 <= r - 1 else -1) for x in Ss), Ss
moves, guesses = {}, {}
def walk(d, r):
    if r == 0:
        if d in guesses: return
        Ss = [sum(S.sig[s][m] * d[m] for m in range(P)) for s in range(S.NO)]
        guesses[d] = S.perms[Ss.index(max(Ss))]; return
    if (r, d) in moves: return
    D, _ = landscape(d, r)
    best = None; bm = None
    for m in range(P):
        tot = [0] * len(ratios)
        for o in (1, -1):
            delta, E = S.child(D, r, m, o); cv = S.U(S.canon(E), r - 1)
            for t, (a, b) in enumerate(ratios): tot[t] += (a if delta > 0 else b) * cv[t]
        tot = tuple(tot)
        if best is None or tot > best: best, bm = tot, m
    moves[(r, d)] = bm
    for o in (1, -1):
        e = list(d); e[bm] += o; walk(tuple(e), r - 1)
walk(tuple([0] * P), N)
root = S.U(S.canon(tuple(0 for _ in range(S.NO))), N)
with open(out, 'w') as f:
    f.write('# lexicographically optimal strategy for ratios %s (values over K!(a+b)^N: %s)\n' % (' '.join('%d:%d' % x for x in ratios), ' '.join(map(str, root))))
    f.write('K %d\nN %d\nPAIRS %s\n' % (K, N, ' '.join('%d%d' % p for p in S.pairs)))
    if (2, 1) in ratios:
        from fractions import Fraction; from math import factorial
        wgt = root[ratios.index((2, 1))]; f.write('WEIGHT %d\nVALUE %s\n' % (wgt, Fraction(wgt, factorial(K) * 3 ** N)))
    for (r, d), m in sorted(moves.items(), key=lambda x: -x[0][0]):
        f.write('M %d %s -> %d %d\n' % (r, ' '.join(map(str, d)), S.pairs[m][0], S.pairs[m][1]))
    for d, o in guesses.items():
        f.write('G %s -> %s\n' % (' '.join(map(str, d)), ' '.join(map(str, o))))
print('moves', len(moves), 'leaves', len(guesses), 'root', root)
