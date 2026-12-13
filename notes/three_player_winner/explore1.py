import sys
from fractions import Fraction
from w3 import *
sys.setrecursionlimit(100000)
N = int(sys.argv[1])
rhos = [(11,10),(13,10),(3,2),(17,10),(2,1),(9,4),(5,2),(3,1),(5,1),(10,1),(100,1)]
models = {rv: make(*rv) for rv in rhos}
# states reachable in N-r games
seen = {}
front = {(0,0,0)}
for t in range(N):
    for d in front:
        seen.setdefault(canon(d), set()).add(N - t)
    nf = set()
    for d in front:
        for e in range(3):
            for sg in (1,-1):
                d1 = list(d); d1[e] += sg; nf.add(canon(tuple(d1)))
    front = nf
cnt = 0
for d in sorted(seen, key=lambda x: sum(map(abs,x))):
    for r in sorted(seen[d]):
        sets = []
        for rv in rhos:
            F, opt = models[rv]
            sets.append('/'.join(opt(d, r)[1]))
        if len(set(sets)) > 1:
            cnt += 1
            print(d, r, ' '.join(f"{rv[0]}/{rv[1]}:{s}" for rv, s in zip(rhos, sets)))
print('p-dependent (state,r):', cnt)
