import pickle, sys
from fractions import Fraction
from collections import Counter
from w3 import PN, PAIRS, ORDERS, S, Zvec
N = int(sys.argv[1]); rmin = int(sys.argv[2])
grid, res = pickle.load(open(f'scan_N{N}.pkl','rb'))
def Zf(d, rho):
    # exact Z in rho units
    M = sum(map(abs,d)); Z=[Fraction(0)]*3
    for s in ORDERS:
        Z[s[0]] += rho**((M+S(d,s))//2)
    return Z
def mm_games(d):
    # R min-margin games
    Ss = {s: S(d,s) for s in ORDERS}
    Sstar = max(Ss.values())
    Dd = {s:(Sstar-Ss[s])//2 for s in ORDERS}
    Zs = [s for s in ORDERS if Dd[s]==0]
    marg = []
    for (i,j) in PAIRS:
        above = lambda s: s.index(i) < s.index(j)
        if any(above(z) for z in Zs) and any(not above(z) for z in Zs): marg.append(0); continue
        side = above(Zs[0])
        marg.append(min(Dd[s] for s in ORDERS if above(s) != side))
    m = min(marg)
    return frozenset(e for e in range(3) if marg[e]==m)
cnt = Counter(); examples = {}
for k in res[grid[0]]:
    d, r = k
    if r < rmin: continue
    mm = mm_games(d)
    for rho in grid:
        s = frozenset(res[rho][k])
        if len(s) == 3: cat = 'ALL'
        else:
            Z = Zf(d, rho)
            order = sorted(range(3), key=lambda x: -Z[x])
            a, b, c = order
            names = {}
            for e,(i,j) in enumerate(PAIRS):
                st = {i,j}
                if st == {a,b}: names[e] = 'L2' if Z[b] > Z[c] else 'L2='
                elif st == {a,c}: names[e] = 'L3' if Z[b] > Z[c] else 'L2='
                else: names[e] = 'NL' if Z[a] > Z[b] else 'NL='
            cat = '+'.join(sorted(names[e] for e in s)) + ('|mm' if s & mm else '|notmm')
        cnt[cat] += 1
        examples.setdefault(cat, (d, r, float(rho)))
for c, n in cnt.most_common(): print(c, n, examples[c])
