#!/usr/bin/env python3
"""lyap_evo.py CHAIN P D0 GENS POP WORKERS OUT
Evolution over basis programs for a Lyapunov pair (V, W) on the K = 4 LE runner-up chain.
Score of a program = largest window L (from a ladder) such that the LP finds coefficients with
Kt W <= W, Kt V <= V + W, V >= 1, W >= 0 on all states of depth in [D0, D0 + L) (states of depth < D0 get free
values). Programs: lists of terms (target, {feature: exponent}, condition)."""
import json, os, random, sys, time
import numpy as np
from multiprocessing import Pool
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lyap_lp import load, features

CHAIN, P, D0, GENS, POP, WORKERS, OUT = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
LADDER = [1, 2, 4, 6, 8, 12, 16, 24, 32]
FEATS = ['m1', 'm2', 'm3', 'g3', 'g4', 'g5', 'g6', 'ysum']
CONDS = [None, None, None, 't12', 't23', 'z1', 'n12', 'n23', 'g3eq', 'g3ne']
EXPS = [x / 2 for x in range(-6, 7) if x != 0]
G = {}

def init():
    dep, sc, ch, w = load(CHAIN)
    keep = dep <= D0 + LADDER[-1]
    F, C = features(sc)
    G.update(dep=dep, ch=ch, w=w, F=F, C=C, s=(P / (1 - P)) ** 0.25)

def colof(term):
    tg, exps, cond = term
    F, C, s = G['F'], G['C'], G['s']
    e = np.zeros(len(F['m1']))
    for f, x in exps.items(): e = e + x * F[f]
    e = np.clip(e, -200, 200)
    v = np.power(s, e)
    if cond: v = v * C[cond]
    return v

def feasible(prog, L):
    dep, ch, w = G['dep'], G['ch'], G['w']
    win = (dep >= D0) & (dep < D0 + L)
    idx = np.nonzero(win)[0]
    cV = [colof(t) for t in prog if t[0] == 'V']; cW = [colof(t) for t in prog if t[0] == 'W']
    if not cV or not cW: return False
    PV = np.stack(cV, 1); PW = np.stack(cW, 1)
    c0, c1 = ch[idx, 0], ch[idx, 1]; w0, w1 = w[idx, 0:1], w[idx, 1:2]
    KV = w0 * PV[c0] + w1 * PV[c1]; KW = w0 * PW[c0] + w1 * PW[c1]
    nV, nW = PV.shape[1], PW.shape[1]
    A1 = np.hstack([np.zeros((len(idx), nV)), KW - PW[idx]])
    A2 = np.hstack([KV - PV[idx], -PW[idx]])
    A3 = np.hstack([-PV[idx], np.zeros((len(idx), nW))])
    A4 = np.hstack([np.zeros((len(idx), nV)), -PW[idx]])
    A = np.vstack([A1, A2, A3, A4]); b = np.concatenate([np.zeros(2 * len(idx)), -np.ones(len(idx)), np.zeros(len(idx))])
    sc = np.maximum(np.abs(A).max(1), 1e-300); A = A / sc[:, None]; b = b / sc
    res = linprog(np.zeros(nV + nW), A_ub=A, b_ub=b, bounds=[(-1e8, 1e8)] * (nV + nW), method='highs', options={'time_limit': 60})
    return res.status == 0

def score(prog):
    best = 0
    for L in LADDER:
        try:
            ok = feasible(prog, L)
        except Exception:
            ok = False
        if not ok: break
        best = L
    return best

def rterm(rng):
    k = rng.choice([1, 1, 2, 2, 3])
    exps = {f: rng.choice(EXPS) for f in rng.sample(FEATS, k)}
    return [rng.choice(['V', 'W']), exps, rng.choice(CONDS)]

def rprog(rng):
    prog = [['V', {}, None], ['W', {'m1': -1.0}, None]] + [rterm(rng) for _ in range(rng.randrange(8, 30))]
    return prog

def mutate(prog, rng):
    p = json.loads(json.dumps(prog))
    for _ in range(rng.randrange(1, 4)):
        r = rng.random()
        if r < 0.4: p.append(rterm(rng))
        elif r < 0.6 and len(p) > 4: p.pop(rng.randrange(2, len(p)))
        else:
            i = rng.randrange(len(p)); t = p[i]
            if t[1] and rng.random() < 0.6:
                f = rng.choice(list(t[1].keys())); t[1][f] = rng.choice(EXPS)
            else: t[2] = rng.choice(CONDS)
    return p

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    rng = random.Random(int(time.time()))
    log = open(os.path.join(OUT, 'log.jsonl'), 'a')
    pop = [rprog(rng) for _ in range(POP)]
    best = (-1, None)
    with Pool(WORKERS, initializer=init) as pool:
        for gen in range(GENS):
            scores = pool.map(score, pop)
            ranked = sorted(zip(scores, [-len(p) for p in pop], range(len(pop))), reverse=True)
            for s_, _, i in ranked[:3]:
                log.write(json.dumps({'gen': gen, 'score': s_, 'n': len(pop[i]), 'prog': pop[i]}) + '\n')
            log.flush()
            if ranked[0][0] > best[0]:
                best = (ranked[0][0], pop[ranked[0][2]])
                open(os.path.join(OUT, 'best.json'), 'w').write(json.dumps({'gen': gen, 'score': best[0], 'prog': best[1]}))
            print('gen %d best %d (n=%d) median %d' % (gen, ranked[0][0], -ranked[0][1], sorted(scores)[len(scores) // 2]), flush=True)
            elite = [pop[i] for _, _, i in ranked[:max(4, POP // 4)]]
            pop = elite[:] + [mutate(rng.choice(elite), rng) if rng.random() < 0.85 else rprog(rng) for _ in range(POP - len(elite))]
