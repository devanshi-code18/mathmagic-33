#!/usr/bin/env python3
"""Pathwise checks of T3's deterministic lemmas, with the referee's own policy code.
R lemma: on every R-error path, the witness schedule built as in the proof has <= L intervals,
         same-edge intervals disjoint, <= K-2 marks per block, each witness increment <= -H_B,
         and K*score <= L-1 (score = sum A_j Z_j, A in {a,b}).
W lemma: weights <= running max of m + 1; at every u attaining M, K-1 edges with weights in [M,M+1];
         on a W-error path some u-edge has x(N) <= 0 and K*sum_e [f(x_e(u)) + f(x_e(N)-x_e(u))] <= K-2.
Usage: verify_paths.py R|W K mode N [samples p'] ; mode = exh | rand
"""
import sys, itertools, random
from math import comb
from policies import make_idx, r_choose, w_options, w_apply, w_roots, pairs

def r_path(K, pi0, outcomes, idx, tie='left'):
    """returns history: list of states (pi, x) for t=0..N, list of games (e, mg, k, Z)"""
    L = comb(K, 2)
    pi = tuple(pi0); x = (0,) * L
    hist = [(pi, x)]; games = []
    for Z in outcomes:
        mg, k = r_choose(pi, x, idx, tie)
        A, B = pi[k], pi[k + 1]
        e = idx[A][B]
        xl = list(x); xl[e] += Z; x = tuple(xl)
        winner = min(A, B) if Z == 1 else max(A, B)
        if mg == 0 and winner == B:
            l = list(pi); l[k], l[k + 1] = l[k + 1], l[k]; pi = tuple(l)
        hist.append((pi, x)); games.append((e, mg, k, Z))
    return hist, games

def margins(pi, x, idx):
    K = len(pi)
    out = []
    for k in range(K - 1):
        A, B = pi[k], pi[k + 1]
        out.append(x[idx[A][B]] if A < B else -x[idx[A][B]])
    return out

def r_check(K, hist, games, idx, stats):
    L = comb(K, 2); N = len(games)
    ident = tuple(range(K))
    if hist[-1][0] == ident:
        return
    stats['err'] += 1
    xs = [h[1] for h in hist]
    m = [min(margins(h[0], h[1], idx)) for h in hist]
    # marks
    marks = []  # (u, e, h)
    for e in range(L):
        h = xs[N][e]
        if h >= 2:
            z = max(t for t in range(N + 1) if xs[t][e] == 0)
            tau = min(t for t in range(z + 1, N + 1) if xs[t][e] == h)
            u = tau - 1
            assert games[u][0] == e and games[u][1] == h - 1 == m[u], 'mark premise'
            marks.append((u, e, h))
    # blocks: maximal runs of state times with m>0
    blocks = []; t = 0
    while t <= N:
        if m[t] > 0:
            s = t
            while t + 1 <= N and m[t + 1] > 0:
                t += 1
            blocks.append((s, t)); t += 1
        else:
            t += 1
    intervals = []  # (e, s, t) game times (s,t]
    Hsum = 0
    for (s, f) in blocks:
        bm = [mk for mk in marks if s <= mk[0] <= f]
        if not bm:
            continue
        pis = {hist[t][0] for t in range(s, f + 1)}
        assert len(pis) == 1, 'order not constant in block'
        piB = hist[s][0]
        adj = {idx[piB[k]][piB[k + 1]] for k in range(K - 1)}
        assert all(mk[1] in adj for mk in bm)
        if f < N:
            assert m[f + 1] == 0
            w = games[f][0]  # the pair queried at state f, whose margin falls to zero at f+1
            assert xs[f + 1][w] == 0 and w in adj
        else:
            inv = [idx[piB[k]][piB[k + 1]] for k in range(K - 1) if piB[k] > piB[k + 1]]
            assert inv, 'error path final block must have an inversion'
            w = inv[0]
            assert xs[N][w] < 0
        assert all(mk[1] != w for mk in bm), 'witness carries a mark'
        assert len(bm) <= K - 2, 'too many marks in block'
        stats['maxmarks'] = max(stats['maxmarks'], len(bm))
        u, e0, h0 = max(bm, key=lambda mk: mk[2])
        H = h0 - 1
        xw = xs[u][w]
        assert abs(xw) >= H
        if xw > 0:
            assert f < N
            iv = (w, u, f + 1); inc = xs[f + 1][w] - xs[u][w]
        else:
            z = max(t for t in range(u + 1) if xs[t][w] == 0)
            iv = (w, z, u); inc = xs[u][w] - xs[z][w]
        assert inc <= -H, 'witness increment'
        intervals.append(iv); Hsum += H
    assert len(intervals) <= L
    # same-edge disjointness
    for i1 in range(len(intervals)):
        for i2 in range(i1 + 1, len(intervals)):
            e1, s1, t1 = intervals[i1]; e2, s2, t2 = intervals[i2]
            if e1 == e2:
                assert t1 <= s2 or t2 <= s1, 'overlap'
    # score: K*A in {1, K-1}
    score = 0
    for j, (e, mg, k, Z) in enumerate(games, start=1):
        inb = any(e == ie and s < j <= t for (ie, s, t) in intervals)
        score += (K - 1 if inb else 1) * Z
    assert score <= L - 1, ('score', score)
    stats['maxscore'] = max(stats['maxscore'], score)
    stats['nint'] = max(stats['nint'], len(intervals))
    # also check sum positive bound used in proof
    pos = [xs[N][e] for e in range(L) if xs[N][e] > 0]
    assert len(pos) <= L - 1

def w_path(K, outcomes, choices):
    """choices: list of ints used mod #options for tie-breaking (any rule)."""
    edges = (); hist = [edges]; games = []
    for t, Z in enumerate(outcomes):
        opts = w_options(K, edges)
        opt = opts[choices[t] % len(opts)]
        (u, v) = opt[0]
        winner = min(u, v) if Z == 1 else max(u, v)
        edges = w_apply(edges, opt, winner)
        hist.append(edges); games.append((tuple(sorted((u, v))), Z))
    return hist, games

def w_check(K, hist, games, stats):
    N = len(games); L = comb(K, 2)
    P = pairs(K); pid = {pr: i for i, pr in enumerate(P)}
    # x_e(t) true oriented (smaller label better)
    xs = [[0] * L]
    for (pr, Z) in games:
        r = list(xs[-1]); r[pid[pr]] += Z; xs.append(r)
    # consistency of forest with records
    for t, edges in enumerate(hist):
        d = [0] * L
        for (pa, c, w) in edges:
            i, j = min(pa, c), max(pa, c)
            d[pid[(i, j)]] = w if pa == i else -w
        assert d == xs[t], 'forest/record mismatch'
    mt = []
    for edges in hist:
        mt.append(min(w for (_, _, w) in edges) if len(edges) == K - 1 else 0)
    run = 0
    for t, edges in enumerate(hist):
        run = max(run, mt[t])
        assert all(w <= run + 1 for (_, _, w) in edges), 'weight above running max+1'
    M = max(mt)
    R = w_roots(K, hist[-1])
    if R == [0]:
        return  # surely correct
    if 0 in R and len(R) == 1:
        return
    stats['err'] += 1
    if M == 0:
        sc = sum(min(xs[N][e], (K - 1) * xs[N][e]) for e in range(L))
        assert sc <= K - 2
        return
    us = [t for t in range(N + 1) if mt[t] == M]
    for u in us:
        eu = hist[u]
        assert len(eu) == K - 1 and all(M <= w <= M + 1 for (_, _, w) in eu)
        uedges = [pid[(min(pa, c), max(pa, c))] for (pa, c, w) in eu]
        assert any(xs[N][e] <= 0 for e in uedges), 'no nonpositive u-edge'
        f = lambda z: min(z, (K - 1) * z)  # K*f
        sc = sum(f(xs[u][e]) + f(xs[N][e] - xs[u][e]) for e in range(L))
        assert sc <= K - 2, ('W score', sc)
        stats['maxscore'] = max(stats['maxscore'], sc)

if __name__ == '__main__':
    which = sys.argv[1]; K = int(sys.argv[2]); mode = sys.argv[3]; N = int(sys.argv[4])
    idx = make_idx(K)
    stats = {'paths': 0, 'err': 0, 'maxmarks': 0, 'maxscore': -10**9, 'nint': 0}
    perms = list(itertools.permutations(range(K)))
    if mode == 'exh':
        for outs in itertools.product((1, -1), repeat=N):
            if which == 'R':
                for pi0 in perms:
                    for tie in ('left', 'right'):
                        h, g = r_path(K, pi0, outs, idx, tie); stats['paths'] += 1; r_check(K, h, g, idx, stats)
            else:
                for seed in range(3):
                    rng = random.Random(hash(outs) ^ seed)
                    ch = [rng.randrange(720720) for _ in range(N)]
                    h, g = w_path(K, outs, ch); stats['paths'] += 1; w_check(K, h, g, stats)
    else:
        S = int(sys.argv[5]); pp = float(sys.argv[6]); rng = random.Random(12345 + K * 1000 + N)
        for s in range(S):
            outs = [1 if rng.random() < pp else -1 for _ in range(N)]
            if which == 'R':
                pi0 = perms[rng.randrange(len(perms))]
                h, g = r_path(K, pi0, outs, idx, rng.choice(('left', 'right'))); stats['paths'] += 1; r_check(K, h, g, idx, stats)
            else:
                ch = [rng.randrange(720720) for _ in range(N)]
                h, g = w_path(K, outs, ch); stats['paths'] += 1; w_check(K, h, g, stats)
    print(which, K, mode, N, sys.argv[5:] if mode != 'exh' else '', stats, flush=True)
