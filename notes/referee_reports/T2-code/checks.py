#!/usr/bin/env python3
"""Referee checks for T2's K=3 winner theorems (own code)."""
import sys, math, itertools, random
from fractions import Fraction
from math import comb
from w3ref import FixedX, AtInfinity, exps, M_of, step, canon, PAIRS

GAMES = ['AB', 'AC', 'BC']

def states_upto(Mmax):
    out = []
    for a in range(-Mmax, Mmax + 1):
        for b in range(-Mmax, Mmax + 1):
            for c in range(-Mmax, Mmax + 1):
                if abs(a) + abs(b) + abs(c) <= Mmax:
                    out.append((a, b, c))
    return out

def canon_states(Mmax):
    return sorted({canon(d) for d in states_upto(Mmax)})

def thm7(Nmax):
    xs = [(11, 10), (6, 5), (3, 2), (2, 1), (5, 2), (3, 1), (5, 1), (10, 1), (100, 1), (1001, 1000)]
    for U, V in xs:
        fx = FixedX(U, V); prev = fx.PW(0); ok = True; mingain = None
        for N in range(1, Nmax + 1):
            v = fx.PW(N)
            if not v > prev:
                ok = False; print('  NOT increasing at x=%d/%d N=%d' % (U, V, N))
            g = v - prev; mingain = g if mingain is None or g < mingain else mingain
            prev = v
        print(f'thm7 monotone x={U}/{V} N<={Nmax}: {ok}  min gain={float(mingain):.3e}', flush=True)

def cycle_state(m, orient):
    """margins m=(m1,m2,m3) on cycle A>B, B>C, C>A (orient=+1) or reverse (orient=-1) -> d=(dAB,dAC,dBC)"""
    m1, m2, m3 = m
    if orient == 1:
        return (m1, -m3, m2)
    return (-m1, m3, -m2)

def in_S(d):
    for orient in (1, -1):
        # recover margins
        if orient == 1:
            m1, m3, m2 = d[0], -d[1], d[2]
        else:
            m1, m3, m2 = -d[0], d[1], -d[2]
        ms = (m1, m2, m3)
        if min(ms) >= 0 and max(ms) - min(ms) <= 1:
            return True
    return False

def thm7_cert(kmax):
    xs = [Fraction(1001, 1000), Fraction(11, 10), Fraction(3, 2), Fraction(2), Fraction(7), Fraction(1000)]
    nst = 0; bad_close = 0; bad_ineq = 0; rule_fail = 0
    for k in range(kmax + 1):
        for e in itertools.product((0, 1), repeat=3):
            for orient in (1, -1):
                m = tuple(k + ei for ei in e)
                d = cycle_state(m, orient); nst += 1
                assert in_S(d)
                # closure: every game has a result staying in S
                for t in range(3):
                    if not any(in_S(step(d, t, sg)) for sg in (1, -1)):
                        bad_close += 1
                # T2's literal rule: lower if strict max, else raise (in cycle direction)
                for i in range(3):
                    strict = all(m[i] > m[j] for j in range(3) if j != i)
                    nm = list(m); nm[i] += -1 if strict else 1
                    if min(nm) < 0 and m[i] == 0:
                        continue
                    if not in_S(cycle_state(tuple(nm), orient)):
                        rule_fail += 1
                # p R2 > q R1 i.e. x Z2 > Z1 (Z_y = x^a + x^b)
                for x in xs:
                    Z = sorted([x ** a + x ** b for (a, b) in [exps(d, y) for y in range(3)]], reverse=True)
                    if not x * Z[1] > Z[0]:
                        bad_ineq += 1
    print(f'thm7 certificate: {nst} states of S (k<={kmax}); closure failures={bad_close}; '
          f'x*R2>R1 failures={bad_ineq}; literal-rule failures (tied max raised)={rule_fail}', flush=True)

def opt_sets(fx, ds, r):
    return {d: fx.opt_set(d, r) for d in ds}

def thm8(Mmax):
    xs = [(2, 1), (201, 100), (3, 1), (7, 2), (10, 1), (1000, 1)]
    ds0 = canon_states(Mmax); ds1 = canon_states(Mmax - 1)
    base0 = base1 = None; diff0 = diff1 = 0
    for U, V in xs:
        fx = FixedX(U, V)
        s0 = opt_sets(fx, ds0, 0); s1 = opt_sets(fx, ds1, 1)
        if base0 is None:
            base0, base1 = s0, s1
        else:
            diff0 += sum(1 for d in ds0 if s0[d] != base0[d]); diff1 += sum(1 for d in ds1 if s1[d] != base1[d])
    print(f'thm8: states M<={Mmax} (r=0: {len(ds0)}, r=1: {len(ds1)}); differences across x in {xs}: guess {diff0}, last game {diff1}', flush=True)
    # sharpness: x just below 2
    for (U, V) in [(199, 100), (1999, 1000)]:
        fx = FixedX(U, V); s0 = opt_sets(fx, ds0, 0); s1 = opt_sets(fx, ds1, 1)
        print(f'   below 2: x={U}/{V}: guess sets differing from x>=2: {sum(1 for d in ds0 if s0[d] != base0[d])}, '
              f'last-game sets differing: {sum(1 for d in ds1 if s1[d] != base1[d])}', flush=True)

def thm9(Rmax, rmax):
    for r in range(0, rmax + 1):
        ds = canon_states(Rmax - r)
        thr = 2 ** (r + 1)
        xa = FixedX(thr * 1000 + 1, 1000); xb = FixedX(thr * 7 + 3, 7); xc = FixedX(10 ** 9, 1)
        sa = opt_sets(xa, ds, r); sb = opt_sets(xb, ds, r); sc = opt_sets(xc, ds, r)
        nd = sum(1 for d in ds if not (sa[d] == sb[d] == sc[d]))
        # also compare F as polynomials: value at infinity order equals fixed-x value pattern (skip)
        print(f'thm9 r={r}: {len(ds)} canonical states (M+r<={Rmax}); optimal-set differences among x in (2^(r+1), inf): {nd}', flush=True)

def thm4(kmax):
    for k in range(3, kmax + 1):
        f = lambda x: x ** (k - 1) - sum(x ** j for j in range(k - 1))
        lo, hi = 1.0, 2.0
        for _ in range(200):
            mid = (lo + hi) / 2
            (lo, hi) = (mid, hi) if f(mid) < 0 else (lo, mid)
        th = (lo + hi) / 2
        a = Fraction(th).limit_denominator(10 ** 12) - Fraction(1, 10 ** 9)
        b = Fraction(th).limit_denominator(10 ** 12) + Fraction(1, 10 ** 9)
        d = (k, 0, 0)
        sa = FixedX(a.numerator, a.denominator).opt_set(d, 1); sb = FixedX(b.numerator, b.denominator).opt_set(d, 1)
        print(f'thm4 k={k}: theta={th:.12f}  below: {sorted(GAMES[t] for t in sa)}  above: {sorted(GAMES[t] for t in sb)}', flush=True)

def prop6(Nmax):
    ai = AtInfinity()
    for N in range(2, Nmax + 1):
        F = ai.F((0, 0, 0), N)
        F = list(F) + [0] * (N + 1 - len(F))
        a = [F[N - j] for j in range(N + 1)]   # coefficient of p^(N-j) q^j
        e = (N - 2) // 3
        full = all(a[j] == 6 * comb(N, j) for j in range(e + 1))
        nxt = a[e + 1] < 6 * comb(N, e + 1) if e + 1 <= N else None
        cN = 6 * comb(N, e + 1) - a[e + 1]
        if N % 3 == 1: claim = 4 if N >= 4 else None
        elif N % 3 == 0: claim = 4 * N + 4 if N >= 9 else None
        else: claim = 18 * e * e + 30 * e + 20 if N >= 14 else None
        print(f'prop6 N={N}: e={e} a_j=6C(N,j) for j<=e: {full}; a_(e+1)<6C: {nxt}; c_N={cN} claim={claim} {"OK" if claim in (None, cN) else "MISMATCH"}', flush=True)

def duel(Nmax):
    # duel model with exact fractions at p=2/3: posterior of each duel pi = x^d/(1+x^d)
    x = Fraction(2); p = Fraction(2, 3); q = 1 - p
    from functools import lru_cache
    def sig(k): return x ** k / (1 + x ** k)
    @lru_cache(None)
    def V(d, r):
        if r == 0:
            pi = [sig(v) for v in d]   # pi_AB, pi_AC, pi_BC: prob first beats second
            return max(pi[0] * pi[1], (1 - pi[0]) * pi[2], (1 - pi[1]) * (1 - pi[2]))
        best = 0
        for t in range(3):
            P = p * sig(d[t]) + q * (1 - sig(d[t]))   # prob first player of duel t wins
            v = P * V(step(d, t, 1), r - 1) + (1 - P) * V(step(d, t, -1), r - 1)
            best = max(best, v)
        return best
    fx = FixedX(2, 1)
    for N in range(Nmax + 1):
        assert Fraction(4, 3) * V((0, 0, 0), N) == fx.PW(N), N
    print(f'duel reduction: (4/3) * duel value == P_W(3,N) exactly at p=2/3 for N<={Nmax}', flush=True)

def interchange(trials, seed=1):
    rng = random.Random(seed); bad = 0
    for _ in range(trials):
        U, V = rng.choice([(2, 1), (3, 2), (5, 1), (11, 10), (7, 3)])
        fx = FixedX(U, V); W = U + V
        d = tuple(rng.randint(-4, 4) for _ in range(3)); r = rng.randint(2, 6)
        # values in normalised units: use F with child weights: V_g(t) ∝ sum c F(child); identity in F units
        def Vg(dd, rr, t):
            return sum((1 if abs(step(dd, t, sg)[t]) > abs(dd[t]) else U * V) * fx.F(step(dd, t, sg), rr - 1) for sg in (1, -1))
        def loss(dd, rr, t):
            return fx.F(dd, rr) - Vg(dd, rr, t)
        for e, f in itertools.permutations(range(3), 2):
            lhs = Vg(d, r, e) - Vg(d, r, f)
            rhs = sum((1 if abs(step(d, e, sg)[e]) > abs(d[e]) else U * V) * loss(step(d, e, sg), r - 1, f) for sg in (1, -1)) \
                - sum((1 if abs(step(d, f, sg)[f]) > abs(d[f]) else U * V) * loss(step(d, f, sg), r - 1, e) for sg in (1, -1))
            if lhs != rhs: bad += 1
    print(f'interchange identity: {trials} random (state, r, x), all ordered game pairs: failures={bad}', flush=True)

if __name__ == '__main__':
    cmd = sys.argv[1]; args = [int(a) for a in sys.argv[2:]]
    {'thm7': thm7, 'cert': thm7_cert, 'thm8': thm8, 'thm9': thm9, 'thm4': thm4, 'prop6': prop6, 'duel': duel, 'inter': interchange}[cmd](*args)
