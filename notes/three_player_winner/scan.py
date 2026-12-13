# grid scan of optimal game sets over rho for all canonical states with M(d)+r <= N
import sys, itertools, pickle
from fractions import Fraction
from w3 import PAIRS, PN, ORDERS, S, canon
N = int(sys.argv[1])
grid = [Fraction(int(x.split('/')[0]), int(x.split('/')[1])) if '/' in x else Fraction(int(x)) for x in sys.argv[2].split(',')]
# canonical states with M <= N
states = set()
for a in range(-N, N+1):
    for b in range(-N, N+1):
        for c in range(-N, N+1):
            if abs(a)+abs(b)+abs(c) <= N:
                states.add(canon((a,b,c)))
states = sorted(states, key=lambda d: sum(map(abs,d)))
def solve(u, v):
    F = {}
    OPT = {}
    for r in range(0, N+1):
        for d in states:
            M = sum(map(abs,d))
            if M + r > N: continue
            if r == 0:
                Z = [0,0,0]
                for s in ORDERS:
                    Ss = S(d,s); Z[s[0]] += u**((M+Ss)//2) * v**((M-Ss)//2)
                F[(d,0)] = max(Z)
            else:
                vals = []
                for e in range(3):
                    tot = 0
                    for sg in (1,-1):
                        d1 = list(d); d1[e] += sg
                        c = 1 if abs(d1[e]) > abs(d[e]) else u*v
                        tot += c * F[(canon(tuple(d1)), r-1)]
                    vals.append(tot)
                m = max(vals); F[(d,r)] = m
                OPT[(d,r)] = tuple(e for e in range(3) if vals[e] == m)
    return F, OPT
res = {}
for rho in grid:
    F, OPT = solve(rho.numerator, rho.denominator)
    res[rho] = OPT
    print('done', rho, file=sys.stderr)
pickle.dump((grid, res), open(f'scan_N{N}.pkl','wb'))
