#!/usr/bin/env python3
"""lyap_lp.py: LP fit + deep validation of Lyapunov pairs (V, W) on the K = 4 LE runner-up chain.
Inequalities (normalized kernel Kt): Kt W <= W, Kt V <= V + c W, V >= 1, W >= 0.
A program = list of terms (target, exps, cond): target 'V' or 'W'; exps = dict feature -> exponent (value s^{sum});
cond = name of a state indicator or None. The LP chooses the coefficients on states of depth < DFIT; the pair is then
checked on every exported state; score = first depth with a violation (or the export depth)."""
import json, sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack, hstack, identity, diags

def load(fn):
    raw = open(fn, 'rb').read(); n = np.frombuffer(raw[:4], np.int32)[0]
    rec = np.frombuffer(raw[4:], dtype=np.dtype([('i', np.int32, 9), ('w', np.float64, 2)]), count=n)
    return rec['i'][:, 0], rec['i'][:, 1:7].astype(np.int64), rec['i'][:, 7:9], rec['w']

def features(sc):
    # pair order (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
    import itertools
    prs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    S = []
    for perm in itertools.permutations(range(4)):
        pos = [0] * 4
        for k, x in enumerate(perm): pos[x] = k
        sg = np.array([1 if pos[i] < pos[j] else -1 for i, j in prs])
        S.append(sc @ sg)
    S = np.sort(np.stack(S, 1), 1)[:, ::-1]
    adj = sc[:, [0, 3, 5]]; madj = np.sort(adj, 1)
    F = {}
    for k in range(1, 8): F['g%d' % (k + 1)] = (S[:, 0] - S[:, k]) / 2.0   # g2 = m1, g3, ...
    F['m1'], F['m2'], F['m3'] = madj[:, 0], madj[:, 1], madj[:, 2]
    F['S1'] = S[:, 0]
    F['ysum'] = sc[:, [1, 4, 2]].sum(1)
    # nonadjacent score spanning the two smallest adjacent pairs when they are consecutive, else large
    C = {}
    C['t12'] = (madj[:, 0] == madj[:, 1]); C['t23'] = (madj[:, 1] == madj[:, 2])
    C['z1'] = (madj[:, 0] == 0); C['n12'] = ~C['t12']; C['n23'] = ~C['t23']
    C['g3eq'] = (F['g3'] == F['g2']); C['g3ne'] = ~C['g3eq']
    return F, C

def basis(prog, F, C, s, dep=None):
    cols = {'V': [], 'W': []}
    for (tg, exps, cond) in prog:
        if exps == 'local':
            for i in np.nonzero(dep <= cond)[0]:
                v = np.zeros(len(F['m1'])); v[i] = 1.0; cols[tg].append(v)
            continue
        e = np.zeros(len(F['m1']))
        for f, x in exps.items(): e = e + x * F[f]
        v = np.power(s, e)
        if cond: v = v * C[cond]
        cols[tg].append(v)
    return [np.stack(cols[t], 1) if cols[t] else np.zeros((len(F['m1']), 0)) for t in ('V', 'W')]

def run(prog, chainfn, p, c, DFIT, verbose=True):
    dep, sc, ch, w = load(chainfn)
    s = (p / (1 - p)) ** 0.25
    F, C = features(sc)
    PV, PW = basis(prog, F, C, s, dep)
    nV, nW = PV.shape[1], PW.shape[1]
    D = dep.max()
    inner = dep < D
    def Kt(P):
        out = np.zeros_like(P)
        out[inner] = w[inner, 0:1] * P[ch[inner, 0]] + w[inner, 1:2] * P[ch[inner, 1]]
        return out
    KV, KW = Kt(PV), Kt(PW)
    fit = dep < DFIT
    # rows: [KW - W] beta <= 0 ; [KV - V] alpha - c W beta <= 0 ; -V alpha <= -1 ; -W beta <= 0
    A1 = np.hstack([np.zeros((fit.sum(), nV)), (KW - PW)[fit]])
    A2 = np.hstack([(KV - PV)[fit], -c * PW[fit]])
    fit2 = dep <= DFIT
    A3 = np.hstack([-PV[fit2], np.zeros((fit2.sum(), nW))])
    A4 = np.hstack([np.zeros((fit2.sum(), nV)), -PW[fit2]])
    A = np.vstack([A1, A2, A3, A4]); b = np.concatenate([np.zeros(fit.sum() * 2), -np.ones(fit2.sum()), np.zeros(fit2.sum())])
    sc_ = np.maximum(np.abs(A).max(1), 1e-300); A = A / sc_[:, None]; b = b / sc_
    root = 0
    cobj = np.concatenate([PV[root], PW[root]])
    t0 = time.time()
    res = linprog(cobj, A_ub=A, b_ub=b, bounds=[(-1e6, 1e6)] * (nV + nW), method='highs')
    if res.status != 0:
        if verbose: print('LP infeasible/failed at DFIT=%d: %s (%.1fs)' % (DFIT, res.message, time.time() - t0))
        return -1, None
    x = res.x; al, be = x[:nV], x[nV:]
    V = PV @ al; W = PW @ be; KVv = KV @ al; KWv = KW @ be
    bad = np.zeros(len(dep), bool)
    bad[inner] = (KWv[inner] > W[inner] * (1 + 1e-9) + 1e-300) | (KVv[inner] > (V[inner] + c * W[inner]) * (1 + 1e-9))
    bad |= (V < 1 - 1e-9) | (W < -1e-12)
    first = int(dep[bad].min()) if bad.any() else int(D)
    if verbose:
        print('LP ok DFIT=%d obj=%.4g  first violation depth=%d (export depth %d), #bad=%d  (%.1fs)' % (DFIT, res.fun, first, D, bad.sum(), time.time() - t0))
    return first, x

if __name__ == '__main__':
    prog = json.load(open(sys.argv[1])); chainfn = sys.argv[2]; p = float(sys.argv[3]); c = float(sys.argv[4]); DFIT = int(sys.argv[5])
    first, x = run(prog, chainfn, p, c, DFIT)
    print('SCORE', first, 'coef', None if x is None else [round(v, 6) for v in x])
