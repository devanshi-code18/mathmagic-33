#!/usr/bin/env python3
"""Referee's own implementation of T3's two policies (R: adjacent min-margin; W: forest).
Truth is fixed to identity (player 0 best).
R: uniform over all K! starting orders == uniform prior (policy is label-equivariant).
W: uniform random tie-breaking (equivariant) -> error identical for every truth.
Exact integer masses (r_dp, w_dp) or floats with pruning (r_fdp, w_fdp)."""
import itertools, math
from math import comb, lcm, factorial


def pairs(K):
    return [(i, j) for i in range(K) for j in range(i + 1, K)]


# ---------------- R policy ----------------
def r_choose(pi, x, idx, tie):
    K = len(pi)
    best = None
    for k in range(K - 1):
        A, B = pi[k], pi[k + 1]
        mg = x[idx[A][B]] if A < B else -x[idx[A][B]]
        assert mg >= 0, (pi, x)
        if best is None or mg < best[0] or (tie == 'right' and mg == best[0]):
            best = (mg, k)
    return best


def r_step(pi, x, idx, tie, better_wins):
    mg, k = r_choose(pi, x, idx, tie)
    A, B = pi[k], pi[k + 1]
    e = idx[A][B]
    xl = list(x)
    xl[e] += 1 if better_wins else -1
    winner = min(A, B) if better_wins else max(A, B)
    npi = pi
    if mg == 0 and winner == B:
        l = list(pi)
        l[k], l[k + 1] = l[k + 1], l[k]
        npi = tuple(l)
    return npi, tuple(xl), (e, mg, k)


def make_idx(K):
    idx = [[None] * K for _ in range(K)]
    for t, (i, j) in enumerate(pairs(K)):
        idx[i][j] = idx[j][i] = t
    return idx


def r_generic(K, wp, wq, Nmax, tie='left', starts=None, thr=None, one=1):
    """yields (N, errR, errW, total_mass, nstates, dropped). masses scaled by start count (exact) or prob (float)."""
    L = comb(K, 2)
    idx = make_idx(K)
    ident = tuple(range(K))
    if starts is None:
        starts = list(itertools.permutations(range(K)))
    states = {}
    for pi in starts:
        k0 = (pi, (0,) * L)
        states[k0] = states.get(k0, 0) + one
    dropped = 0
    trans = {}
    for N in range(Nmax + 1):
        eR = 0; eW = 0; tot = 0
        for (pi, x), v in states.items():
            tot += v
            if pi != ident:
                eR += v
                if pi[0] != 0:
                    eW += v
        yield N, eR, eW, tot, len(states), dropped
        if N == Nmax:
            break
        new = {}
        for st, v in states.items():
            if thr is not None and v < thr:
                dropped += v
                continue
            pi, x = st
            for bw, w in ((True, wp), (False, wq)):
                npi, nx, _ = r_step(pi, x, idx, tie, bw)
                key = (npi, nx)
                new[key] = new.get(key, 0) + v * w
        states = new


def r_dp(K, pn, ps, Nmax, tie='left', starts=None):
    """exact: yields (N, errR_num, errW_num, denom, nstates)"""
    ns = factorial(K) if starts is None else len(starts)
    for N, eR, eW, tot, nst, _ in r_generic(K, pn, ps - pn, Nmax, tie, starts):
        yield N, eR, eW, ns * ps ** N, nst


def r_fdp(K, p, Nmax, thr=0.0, tie='left', starts=None):
    ns = factorial(K) if starts is None else len(starts)
    for N, eR, eW, tot, nst, dr in r_generic(K, p, 1 - p, Nmax, tie, starts, thr if thr > 0 else None, one=1.0 / ns):
        yield N, eR, eW, nst, dr


# ---------------- W policy (forest) ----------------
# state: tuple sorted of (parent, child, weight); weight>0 = net wins parent over child

def w_roots(K, edges):
    ch = {c for (_, c, _) in edges}
    return [v for v in range(K) if v not in ch]


def w_options(K, edges):
    if len(edges) < K - 1:
        R = w_roots(K, edges)
        return [((r1, r2), None) for r1, r2 in itertools.combinations(R, 2)]
    mw = min(w for (_, _, w) in edges)
    return [((pa, c), t) for t, (pa, c, w) in enumerate(edges) if w == mw]


def w_apply(edges, opt, winner):
    (u, v), t = opt
    el = list(edges)
    if t is None:
        loser = v if winner == u else u
        el.append((winner, loser, 1))
    else:
        pa, c, w = el[t]
        if winner == pa:
            el[t] = (pa, c, w + 1)
        else:
            if w == 1:
                el.pop(t)
            else:
                el[t] = (pa, c, w - 1)
    return tuple(sorted(el))


def w_generic(K, wp, wq, Nmax, exact, thr=None):
    L = comb(K, 2)
    D = lcm(*range(1, max(L, K - 1) + 1)) if exact else 1
    Dout = lcm(*range(1, K + 1))
    states = {(): 1 if exact else 1.0}
    dropped = 0
    for N in range(Nmax + 1):
        num = 0
        for edges, v in states.items():
            R = w_roots(K, edges)
            if exact:
                good = Dout // len(R) if 0 in R else 0
                num += v * (Dout - good)
            else:
                num += v * (1 - (1.0 / len(R) if 0 in R else 0.0))
        yield N, num, len(states), dropped, D, Dout
        if N == Nmax:
            break
        new = {}
        for edges, v in states.items():
            if thr is not None and v < thr:
                dropped += v
                continue
            opts = w_options(K, edges)
            c = len(opts)
            share = v * (D // c) if exact else v / c
            for opt in opts:
                (u, vv) = opt[0]
                for winner, w in ((min(u, vv), wp), (max(u, vv), wq)):
                    ne = w_apply(edges, opt, winner)
                    new[ne] = new.get(ne, 0) + share * w
        states = new


def w_dp(K, pn, ps, Nmax):
    for N, num, nst, _, D, Dout in w_generic(K, pn, ps - pn, Nmax, True):
        yield N, num, (ps * D) ** N * Dout, nst


def w_fdp(K, p, Nmax, thr=0.0):
    for N, num, nst, dr, _, _ in w_generic(K, p, 1 - p, Nmax, False, thr if thr > 0 else None):
        yield N, num, nst, dr


def C_a(a, p):
    q = 1 - p
    return -math.log(p ** a * q ** (1 - a) + p ** (1 - a) * q ** a)


def logfrac(num, den):
    if num == 0:
        return float('-inf')
    return math.log(num) - math.log(den)
