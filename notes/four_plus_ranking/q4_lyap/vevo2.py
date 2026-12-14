#!/usr/bin/env python3
"""wevo.py CHAIN P D0 D1 GENS POP WORKERS OUT
Evolution over W-term families: a family = list of (exponent vector over gap differences, indicator); inner solve =
elastic LP (W = sum c_j phi_j, c_j >= 0, W >= s^{4 g2 - S1}, Kt W <= W + slack) on depths [D0, D1);
score = total slack (lower better; 0 = superharmonic W on the window)."""
import json, os, random, sys, time
import numpy as np
from multiprocessing import Pool
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lyap_lp import load
CHAIN, P, D0, D1, GENS, POP, WORKERS, OUT, WSOL = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8], sys.argv[9]
NG = 12   # gaps g2..g13
G = {}
def init():
    import itertools
    dep, sc, ch, w = load(CHAIN)
    prs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    S = []
    for perm in itertools.permutations(range(4)):
        pos = [0] * 4
        for k, x in enumerate(perm): pos[x] = k
        sg = np.array([1 if pos[i] < pos[j] else -1 for i, j in prs]); S.append(sc @ sg)
    S = np.sort(np.stack(S, 1), 1)[:, ::-1]
    gg = (S[:, :1] - S) / 2.0          # gg[:, k] = g_{k+1}; gg[:,1] = g2
    keep = (dep >= D0) & (dep <= D1)
    G.update(dep=dep, ch=ch, w=w, gg=gg, S1=S[:, 0].astype(float), s=(P / (1 - P)) ** 0.25)
    sol = json.load(open(WSOL)); Wv = np.zeros(len(dep))
    for t, c in zip(sol['fam'], sol['c']):
        if c > 0: Wv += c * phiW(t)
    G['W'] = Wv
def phiW(t):
    ex, ind = t; gg, s = G['gg'], G['s']
    e = -G['S1'].copy()
    for k, a in ex.items(): e = e + a * gg[:, int(k)]
    v = np.power(s, np.clip(e, -300, 300))
    for (i, j) in ind: v = v * (gg[:, i] == gg[:, j])
    return v
def phi(t):
    ex, ind = t; gg, s = G['gg'], G['s']
    e = np.zeros(len(G['S1']))
    for k, a in ex.items(): e = e + a * (G['S1'] if k == 'S1' else gg[:, int(k)])
    v = np.power(s, np.clip(e, -300, 300))
    for (i, j) in ind: v = v * (gg[:, i] == gg[:, j])
    return v
def score(fam):
    try:
        dep, ch, w = G['dep'], G['ch'], G['w']
        win = np.nonzero((dep >= D0) & (dep < D1))[0]; nw = len(win)
        Pm = np.stack([phi(t) for t in fam], 1)
        KP = w[win, 0:1] * Pm[ch[win, 0]] + w[win, 1:2] * Pm[ch[win, 1]]
        Wc = G['W'][win][:, None]
        A1 = np.hstack([KP - Pm[win], -Wc]); A2 = np.hstack([-Pm[win], np.zeros((nw, 1))])
        r1 = np.maximum(np.abs(A1).max(1), 1e-300); r2 = np.maximum(np.abs(A2).max(1), 1e-300)
        A1 /= r1[:, None]; A2 /= r2[:, None]
        nt = len(fam) + 1
        A = sv([sh([csr_matrix(A1), -identity(nw)]), sh([csr_matrix(A2), csr_matrix((nw, nw))])]).tocsr()
        b = np.concatenate([np.zeros(nw), -np.ones(nw) / r2])
        res = linprog(np.concatenate([np.zeros(nt), np.ones(nw)]), A_ub=A, b_ub=b, bounds=[(-1e6, 1e6)] * (nt - 1) + [(0, 1e9)] + [(0, None)] * nw, method='highs', options={'time_limit': 300})
        if res.status != 0: return 1e9
        return float(res.x[nt:].sum())
    except Exception as e:
        return 1e9
def rterm(rng):
    k = rng.choice([1, 2, 2, 3])
    ex = {'1': rng.choice([0, 1, 3])}
    if rng.random() < 0.3: ex = {'1': rng.choice([2, 4]), 'S1': -1}
    for _ in range(k - 1):
        j = rng.randrange(2, NG); ex[str(j)] = ex.get(str(j), 0) + rng.choice([-2, -1, -1, 1])
    ind = []
    for _ in range(rng.choice([0, 0, 1, 1, 2])):
        i = rng.randrange(0, 8); ind.append((i, i + 1 + rng.randrange(0, 4)))
    return (ex, ind)
def seedfam():
    fam = [({'1': 1}, []), ({'1': 3, '2': -2}, []), ({'1': 3, '3': -2}, []), ({'1': 3, '2': -1, '3': -1}, []), ({'1': 0}, [])]
    return fam
def mutate(f, rng):
    f = json.loads(json.dumps(f)); f = [(t[0], [tuple(x) for x in t[1]]) for t in f]
    for _ in range(rng.randrange(1, 4)):
        r = rng.random()
        if r < 0.5: f.append(rterm(rng))
        elif r < 0.7 and len(f) > 5: f.pop(rng.randrange(5, len(f)))
        else:
            i = rng.randrange(len(f)); f[i] = rterm(rng)
    return f
if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True); rng = random.Random(int(time.time()))
    log = open(os.path.join(OUT, 'log.jsonl'), 'a')
    pop = [seedfam() + [rterm(rng) for _ in range(rng.randrange(10, 40))] for _ in range(POP)]
    SEEDB = os.environ.get('SEEDBEST')
    if SEEDB:
        bf = json.load(open(SEEDB))['fam']; bf = [(t[0], [tuple(x) for x in t[1]]) for t in bf]
        for i in range(POP // 4): pop[i] = mutate(bf, rng) if i else bf
    best = 1e18
    with Pool(WORKERS, initializer=init) as pool:
        for gen in range(GENS):
            sc = pool.map(score, pop)
            rk = sorted(range(len(pop)), key=lambda i: (sc[i], len(pop[i])))
            if sc[rk[0]] < best:
                best = sc[rk[0]]; open(os.path.join(OUT, 'best.json'), 'w').write(json.dumps({'gen': gen, 'slack': best, 'fam': pop[rk[0]]}))
            log.write(json.dumps({'gen': gen, 'best': sc[rk[0]], 'n': len(pop[rk[0]]), 'median': sorted(sc)[len(sc) // 2]}) + '\n'); log.flush()
            print('gen %d best slack %.4g (n=%d) median %.4g' % (gen, sc[rk[0]], len(pop[rk[0]]), sorted(sc)[len(sc) // 2]), flush=True)
            elite = [pop[i] for i in rk[:max(4, POP // 4)]]
            pop = elite + [mutate(rng.choice(elite), rng) for _ in range(POP - len(elite))]
