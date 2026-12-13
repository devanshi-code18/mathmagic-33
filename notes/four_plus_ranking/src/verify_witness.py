# verify_witness.py: independent check of window-lower-bound pair witnesses (K=4, p=2/3).
# For states d1, d2 with r games left: compute windows W_L (orders with D_s <= L, with values) and the optimal game
# sets (landdp, exact); report whether some relabelling h (players + reversal) maps W_L(d1) onto W_L(d2) while the
# optimal sets are disjoint after mapping (then no rule reading only W_L is optimal at both labelled states).
import sys, itertools
from landdp import Solver
S = Solver(4, [(2, 1)]); P = len(S.pairs)
def Dfull(d):
    Ss = [sum(S.sig[s][m] * d[m] for m in range(P)) for s in range(S.NO)]; mx = max(Ss)
    return [(mx - x) // 2 for x in Ss]
def opt(d, r):
    D = tuple((x if x <= r - 1 else -1) for x in Dfull(d)); vals = []
    for m in range(P):
        tot = 0
        for o in (1, -1):
            delta, E = S.child(D, r, m, o); tot += (2 if delta > 0 else 1) * S.U(S.canon(E), r - 1)[0]
        vals.append(tot)
    mx = max(vals); return {m for m in range(P) if vals[m] == mx}
pidx = {p: i for i, p in enumerate(S.pairs)}
def pair_img(img_players, m):
    i, j = S.pairs[m]; a, b = img_players[i], img_players[j]; return pidx[(min(a, b), max(a, b))]
perms = list(itertools.permutations(range(4)))
def check(r, L, d1, d2):
    D1, D2 = Dfull(d1), Dfull(d2); o1, o2 = opt(d1, r), opt(d2, r)
    W1 = {s: D1[s] for s in range(S.NO) if D1[s] <= L}; W2 = {s: D2[s] for s in range(S.NO) if D2[s] <= L}
    res = []
    for gi, img in enumerate(S.group):     # group element: order s -> img[s]; player map from perms index
        pi = perms[gi // 2]
        if {img[s]: v for s, v in W1.items()} == W2:
            o1m = {pair_img(pi, m) for m in o1}
            res.append(not (o1m & o2))
    full_same = any({img[s]: v for s, v in {s: D1[s] for s in range(S.NO) if D1[s] <= r - 1}.items()} == {s: D2[s] for s in range(S.NO) if D2[s] <= r - 1} for img in S.group)
    return o1, o2, res, full_same
for line in sys.stdin:
    t = line.split(); r = int(t[1]); L = int(t[3])
    ds = line.split('[d ')[1:]; d1 = tuple(int(x) for x in ds[0].split('opt')[0].split()); d2 = tuple(int(x) for x in ds[1].split('opt')[0].split())
    o1, o2, res, fs = check(r, L, d1, d2)
    print('r', r, 'L', L, 'd1', d1, 'd2', d2, 'windows W_L match under', len(res), 'relabellings; disjoint optimal sets under some of them (witness valid):', any(res), res, '| full windows equal:', fs)
