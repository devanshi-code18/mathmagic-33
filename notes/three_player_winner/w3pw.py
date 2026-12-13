# Symbolic exact solution of K=3 W for all rho = p/q in (1, inf): F(d,r) as piecewise polynomials, argmax game sets.
import sys, pickle, time, itertools
import flint
from pw import PW, pw_add, pw_max_argmax, X
from w3 import PAIRS, PN, ORDERS, S, canon
R = int(sys.argv[1])
states_by_M = {}
for a in range(-R, R+1):
    for b in range(-R, R+1):
        for c in range(-R, R+1):
            M = abs(a)+abs(b)+abs(c)
            if M <= R: states_by_M.setdefault(M, set()).add(canon((a,b,c)))
F = {}; ARG = {}
t0 = time.time()
for r in range(0, R+1):
    for M in range(0, R - r + 1):
        for d in sorted(states_by_M[M]):
            if r == 0:
                Z = [flint.fmpz_poly([0]) for _ in range(3)]
                for s in ORDERS:
                    k = (M + S(d, s)) // 2
                    Z[s[0]] += X**k
                h, arg = pw_max_argmax([PW.const(z) for z in Z])
                F[(d, 0)] = h; ARG[(d, 0)] = arg      # arg = optimal guesses
            else:
                vals = []
                for e in range(3):
                    tot = None
                    for sg in (1, -1):
                        d1 = list(d); d1[e] += sg; d1 = tuple(d1)
                        f = F[(canon(d1), r-1)]
                        if abs(d1[e]) < abs(d[e]): f = f.shift()
                        tot = f if tot is None else pw_add(tot, f)
                    vals.append(tot)
                h, arg = pw_max_argmax(vals)
                F[(d, r)] = h; ARG[(d, r)] = arg
    print('r', r, 'done', round(time.time()-t0, 1), 'pieces(0,r):', len(F[((0,0,0), r)].polys), flush=True)
def ser(h): return ([(str(b.f), b.idx) for b in h.bps], [[int(c) for c in p.coeffs()] for p in h.polys])
def serarg(arg): return [((str(lo.f), lo.idx) if lo is not None else None, (str(hi.f), hi.idx) if hi is not None else None, sorted(S)) for lo, hi, S in arg]
pickle.dump({'R': R, 'F': {k: ser(v) for k, v in F.items()}, 'ARG': {k: serarg(v) for k, v in ARG.items()}}, open(f'w3pw_R{R}.pkl', 'wb'))
