# K=3 winner objective: exact DP at rational rho = p/q = u/v.
# State d = (dAB, dAC, dBC) net wins. F(d,r) = sum over 2^r leaves of max_x sum_{top s = x} u^((r+M+S)/2) v^((r+M-S)/2),
# M = |dAB|+|dAC|+|dBC| at the root of the subtree, S = S_s(leaf). P_W(N) = F(0,N) / (6 (u+v)^N).
import itertools, sys
from functools import lru_cache
PAIRS = [(0,1),(0,2),(1,2)]
PN = ['AB','AC','BC']
ORDERS = list(itertools.permutations(range(3)))
def S(d, s):
    pos = {x:i for i,x in enumerate(s)}
    tot = 0
    for e,(i,j) in enumerate(PAIRS):
        tot += d[e] if pos[i] < pos[j] else -d[e]
    return tot
def Zvec(d, u, v, extra=0):
    M = sum(abs(x) for x in d) + extra
    Z = [0,0,0]
    for s in ORDERS:
        Ss = S(d, s)
        Z[s[0]] += u**((M+Ss)//2) * v**((M-Ss)//2)
    return Z
def canon(d):
    best = None
    for perm in itertools.permutations(range(3)):
        nd = {}
        for e,(i,j) in enumerate(PAIRS):
            a,b = perm[i],perm[j]
            if a < b: nd[(a,b)] = d[e]
            else: nd[(b,a)] = -d[e]
        t = tuple(nd[pq] for pq in PAIRS)
        if best is None or t > best: best = t
    return best
def make(u, v):
    @lru_cache(maxsize=None)
    def F(d, r):
        if r == 0:
            return max(Zvec(d, u, v))
        return max(child_vals(d, r))
    def child_vals(d, r):
        out = []
        for e in range(3):
            tot = 0
            for sg in (1,-1):
                d1 = list(d); d1[e] += sg; d1 = tuple(d1)
                c = 1 if abs(d1[e]) > abs(d[e]) else u*v
                tot += c * F(canon(d1), r-1)
            out.append(tot)
        return out
    def opt(d, r):
        vals = child_vals(d, r)
        m = max(vals)
        return m, [PN[e] for e in range(3) if vals[e] == m], vals
    return F, opt
if __name__ == '__main__':
    from fractions import Fraction
    u, v, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    sys.setrecursionlimit(10000)
    F, opt = make(u, v)
    for n in range(N+1):
        val = F((0,0,0), n)
        P = Fraction(val, 6*(u+v)**n)
        print(n, val, P, float(P))
