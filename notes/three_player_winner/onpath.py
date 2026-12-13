# states reachable under optimal play (any optimal choice) from the start, N games; compare W-optimal sets to R min-margin sets
import sys, pickle
from fractions import Fraction
from collections import Counter
from w3 import PN, PAIRS, ORDERS, S, canon
from classify_lib import mm_games
N = int(sys.argv[1])
grid, res = pickle.load(open(f'scan_N{N}.pkl','rb'))
cnt = Counter(); ex = {}
for rho in grid:
    OPT = res[rho]
    front = {(0,0,0)}
    for t in range(N):
        r = N - t
        nf = set()
        for d in front:
            s = OPT[(d, r)]
            mm = mm_games(d)
            if len(s) == 3: cat = 'ALL'
            else:
                cat = ('sub' if set(s) <= mm else ('meet' if set(s) & mm else 'disjoint'))
            cnt[cat] += 1
            if cat in ('meet','disjoint'): ex.setdefault((d,r), []).append((float(rho), [PN[e] for e in s], [PN[e] for e in mm]))
            if len(s) == 3 and t > 0: continue
            for e in s:
                for sg in (1,-1):
                    d1 = list(d); d1[e] += sg; nf.add(canon(tuple(d1)))
        front = nf
print(cnt)
for k in sorted(ex, key=lambda k:-k[1]):
    v = ex[k]
    print(k, v[0], v[-1], len(v))
