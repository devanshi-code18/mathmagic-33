# divergence.py K N a1:b1 a2:b2 : find the shallowest states, reachable from the root through moves optimal at both
# ratios, where the optimal move sets at the two ratios are disjoint. Prints the state as the list of near-top orders.
import sys
from landdp import Solver
K = int(sys.argv[1]); N = int(sys.argv[2]); r1 = tuple(map(int, sys.argv[3].split(':'))); r2 = tuple(map(int, sys.argv[4].split(':')))
sys.setrecursionlimit(10000)
S1 = Solver(K, [r1]); S2 = Solver(K, [r2])
def opt_moves(S, D, r):
    vals = []
    for m in range(len(S.pairs)):
        tot = 0
        for o in (1, -1):
            delta, E = S.child(D, r, m, o); a, b = S.ratios[0]
            tot += (a if delta > 0 else b) * S.U(S.canon(E), r - 1)[0]
        vals.append(tot)
    mx = max(vals); return {m for m, v in enumerate(vals) if v == mx}, vals
root = S1.canon(tuple(0 for _ in range(S1.NO)))
frontier = {root}; r = N; found = 0
names = [''.join('ABCDE'[x] for x in p) for p in S1.perms]
while r >= 1 and frontier and not found:
    nxt = set()
    for D in sorted(frontier):
        o1, v1 = opt_moves(S1, D, r); o2, v2 = opt_moves(S2, D, r)
        if not (o1 & o2):
            found += 1
            lv = {}
            for s, x in enumerate(D):
                if x >= 0: lv.setdefault(x, []).append(names[s])
            print('r', r, 'games played', N - r, 'window', ' ; '.join('D=%d: %s' % (k, ' '.join(sorted(v))) for k, v in sorted(lv.items())))
            print('   opt at %d:%d' % r1, sorted(''.join('ABCDE'[i] for i in S1.pairs[m]) for m in o1), ' opt at %d:%d' % r2, sorted(''.join('ABCDE'[i] for i in S1.pairs[m]) for m in o2))
            continue
        for m in o1 & o2:
            for o in (1, -1):
                delta, E = S1.child(D, r, m, o); nxt.add(S1.canon(E))
    frontier = nxt; r -= 1
print('found', found)
