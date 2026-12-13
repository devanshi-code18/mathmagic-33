# mmpath.py K N a:b : states reachable from the root by optimal play (at ratio a:b) where no min-margin game is optimal.
import sys
from landdp import Solver
K = int(sys.argv[1]); N = int(sys.argv[2]); ra = tuple(map(int, sys.argv[3].split(':')))
sys.setrecursionlimit(10000)
S = Solver(K, [ra]); names = [''.join('ABCDE'[x] for x in p) for p in S.perms]
def margins(D):
    mg = []
    for m in range(len(S.pairs)):
        zp = any(D[s] == 0 and S.sig[s][m] > 0 for s in range(S.NO)); zn = any(D[s] == 0 and S.sig[s][m] < 0 for s in range(S.NO))
        if zp and zn: mg.append(0)
        else: mg.append(min([D[s] for s in range(S.NO) if D[s] >= 0 and (S.sig[s][m] > 0) != zp], default=10**9))
    return mg
def opt(D, r):
    vals = []
    for m in range(len(S.pairs)):
        tot = 0
        for o in (1, -1):
            delta, E = S.child(D, r, m, o); a, b = ra
            tot += (a if delta > 0 else b) * S.U(S.canon(E), r - 1)[0]
        vals.append(tot)
    mx = max(vals); return [m for m, v in enumerate(vals) if v == mx], vals
front = {S.canon(tuple(0 for _ in range(S.NO)))}; r = N; shown = 0
while r >= 1 and front:
    nxt = set()
    for D in sorted(front):
        o, vals = opt(D, r); mg = margins(D); mm = min(mg)
        if all(mg[m] > mm for m in o) and shown < 4:
            shown += 1; lv = {}
            for s, x in enumerate(D):
                if x >= 0: lv.setdefault(x, []).append(names[s])
            pn = lambda m: ''.join('ABCDE'[i] for i in S.pairs[m])
            print('r', r, 'played', N - r, '| optimal', [pn(m) for m in o], 'margins', {pn(m): mg[m] for m in range(len(mg))})
            print('   window', ' ; '.join('D=%d: %s' % (k, ' '.join(sorted(v))) for k, v in sorted(lv.items())))
            best_mm = max(vals[m] for m in range(len(mg)) if mg[m] == mm); print('   value optimal', max(vals), 'best min-margin', best_mm)
        for m in o:
            for oo in (1, -1):
                delta, E = S.child(D, r, m, oo); nxt.add(S.canon(E))
    front = nxt; r -= 1
