# For each (d, r) and each rho-interval of the exact argmax structure: is the leader-vs-runner-up game optimal?
# leader/runner-up by P(best) at a rational sample point of the interval (intervals refined by the reward-order changes).
import sys, pickle
from fractions import Fraction
from collections import Counter
import flint
from pw import Alg, rational_between, peval, roots_in, X
from pwio import parsepoly
from w3 import PAIRS, PN, ORDERS, S
R = int(sys.argv[1]); rmax = int(sys.argv[2])
D = pickle.load(open(f'w3pw_R{R}.pkl','rb'))
def alg(t): return None if t is None else Alg(parsepoly(t[0]), t[1])
def Zpolys(d):
    M = sum(map(abs, d)); Z = [flint.fmpz_poly([0])]*3
    Z = [flint.fmpz_poly([0]) for _ in range(3)]
    for s in ORDERS: Z[s[0]] += X**((M + S(d, s))//2)
    return Z
cnt = Counter(); ex = {}
for (d, r), arg in D['ARG'].items():
    if r < 1 or r > rmax: continue
    Z = Zpolys(d)
    for lo, hi, Sset in arg:
        a, b = alg(lo), alg(hi)
        # refine by reward comparisons
        cuts = set()
        for u in range(3):
            for v in range(u+1, 3):
                Dp = Z[u] - Z[v]
                if not Dp.is_zero(): cuts.update(roots_in(Dp, a, b))
        cuts = [a] + sorted(cuts) + [b]
        for k in range(len(cuts)-1):
            c = rational_between(cuts[k], cuts[k+1])
            zv = [peval(z, c) for z in Z]
            top = max(zv); leaders = [x for x in range(3) if zv[x] == top]
            if len(Sset) == 3: cat = 'ALL'
            else:
                if len(leaders) >= 2:
                    l2 = {e for e,(i,j) in enumerate(PAIRS) if i in leaders and j in leaders}
                else:
                    rest = sorted([x for x in range(3) if x != leaders[0]], key=lambda x: -zv[x])
                    second = [x for x in rest if zv[x] == zv[rest[0]]]
                    l2 = {e for e,(i,j) in enumerate(PAIRS) if {i,j} <= set(leaders + second) and (leaders[0] in (i,j))}
                cat = 'L2opt' if (l2 & set(Sset)) else 'L2notopt'
            cnt[(r, cat)] += 1
            if cat == 'L2notopt': ex.setdefault(r, []).append((d, float(c), [PN[e] for e in Sset]))
for k in sorted(cnt): print(k, cnt[k])
for r in sorted(ex): print(r, ex[r][:8])
