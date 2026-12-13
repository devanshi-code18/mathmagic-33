# Exact piecewise-polynomial functions of x = rho = p/q on the open interval (1, infinity).
# A function is PW(bps, polys): bps = sorted list of algebraic numbers in (1, inf), polys = len(bps)+1 fmpz_poly;
# polys[i] is the function on (bps[i-1], bps[i]) with bps[-1] = 1 and bps[len] = inf.
# All functions here are continuous (sums, shifts and maxima of polynomials), so values at breakpoints follow by continuity.
# Algebraic numbers: real root number idx (ascending) of an irreducible primitive integer polynomial (exact identity),
# located by certified arb balls (flint real_roots), refined on demand. No floating point decides anything.
import flint
from fractions import Fraction
from functools import total_ordering

def prim_irred_factors(p):
    out = []
    c, facs = p.factor()
    for f, m in facs:
        if f.degree() <= 0: continue
        if f.leading_coefficient() < 0: f = -f
        out.append(f)
    return out

_rootcache = {}
def _roots_at(f, prec):
    key = (str(f), prec)
    r = _rootcache.get(key)
    if r is None:
        old = flint.ctx.prec
        flint.ctx.prec = prec
        try:
            rr = f.complex_roots()
        finally:
            flint.ctx.prec = old
        r = [z.real for z, m in rr if z.imag.is_zero()]
        r.sort(key=lambda b: float(b.mid()))
        _rootcache[key] = r
    return r

def _arb_to_frac(a):
    m, e = a.mid().man_exp()
    return Fraction(int(m)) * (Fraction(2) ** int(e))

@total_ordering
class Alg:
    __slots__ = ('f', 'idx', 'key', 'prec', 'ball')
    def __init__(self, f, idx):
        self.f = f; self.idx = idx; self.key = (str(f), idx); self.prec = 64
        self.ball = _roots_at(f, 64)[idx]
    def refine(self):
        self.prec *= 2
        if self.prec > 1 << 17: raise RuntimeError('refine overflow')
        self.ball = _roots_at(self.f, self.prec)[self.idx]
    def __eq__(self, other): return isinstance(other, Alg) and self.key == other.key
    def __hash__(self): return hash(self.key)
    def __lt__(self, other):
        if self.key == other.key: return False
        while True:
            if self.ball < other.ball: return True
            if self.ball > other.ball: return False
            if self.prec <= other.prec: self.refine()
            else: other.refine()
    def __float__(self): return float(self.ball.mid())
    def __repr__(self): return f"[{self.f}]#{self.idx}~{float(self):.10g}"
    def cmp_frac(self, q):
        if self.f.degree() == 1:
            cs = self.f.coeffs(); val = Fraction(-int(cs[0]), int(cs[1]))
            return (val > q) - (val < q)
        aq = flint.arb(flint.fmpq(q.numerator, q.denominator))
        while True:
            if self.ball > aq: return 1
            if self.ball < aq: return -1
            self.refine()
    def lower(self):
        old = flint.ctx.prec; flint.ctx.prec = self.prec + 64
        try: return _arb_to_frac(self.ball.lower())
        finally: flint.ctx.prec = old
    def upper(self):
        old = flint.ctx.prec; flint.ctx.prec = self.prec + 64
        try: return _arb_to_frac(self.ball.upper())
        finally: flint.ctx.prec = old

def _simplest_between(L, H):
    m = (L + H) / 2
    for den in (1, 2, 4, 8, 16, 32, 64, 128, 256, 1024, 4096, 65536, 1 << 20, 1 << 30):
        c = Fraction(round(m * den), den)
        if L < c < H: return c
    return m

def rational_between(a, b):
    """a < b; each an Alg, or None (None on the left = 1, on the right = infinity): a rational strictly between"""
    while True:
        L = Fraction(1) if a is None else a.upper()
        if b is None: return L + 1 if a is not None else Fraction(2)
        H = b.lower()
        if L < H: return _simplest_between(L, H)
        try:
            if a is None or (a.prec > b.prec): b.refine()
            else: a.refine()
        except RuntimeError:
            raise RuntimeError(f'cannot separate {a!r} and {b!r}')

def peval(p, q):
    s = Fraction(0)
    for c in reversed(p.coeffs()):
        s = s * q + int(c)
    return s

def _gt(r, a):  # r > a, a Alg or None(=1)
    if a is None: return r.cmp_frac(Fraction(1)) > 0
    return a < r
def _lt(r, b):  # r < b, b Alg or None(=inf)
    if b is None: return True
    return r < b

def roots_in(p, a, b):
    """sorted distinct real roots of p in the open interval (a, b)"""
    out = set()
    for f in prim_irred_factors(p):
        n = len(_roots_at(f, 64))
        for i in range(n):
            r = Alg(f, i)
            if _gt(r, a) and _lt(r, b): out.add(r)
    return sorted(out)

X = flint.fmpz_poly([0, 1])

class PW:
    __slots__ = ('bps', 'polys')
    def __init__(self, bps, polys):
        self.bps = bps; self.polys = polys
    @staticmethod
    def const(p): return PW([], [p])
    def normalize(self):
        bps, polys = [], [self.polys[0]]
        for b, p in zip(self.bps, self.polys[1:]):
            if p == polys[-1]: continue
            bps.append(b); polys.append(p)
        self.bps, self.polys = bps, polys
        return self
    def __repr__(self):
        s = [str(self.polys[0])]
        for b, p in zip(self.bps, self.polys[1:]): s += [f"| {b} |", str(p)]
        return ' '.join(s)
    def piece_at(self, q):
        i = 0
        while i < len(self.bps) and self.bps[i].cmp_frac(q) < 0: i += 1
        return self.polys[i]
    def eval(self, q): return peval(self.piece_at(q), q)
    def shift(self): return PW(list(self.bps), [p * X for p in self.polys])
    def key(self): return (tuple(b.key for b in self.bps), tuple(str(p) for p in self.polys))

def _refine(fs):
    bps = sorted(set().union(*[set(f.bps) for f in fs]))
    out = []
    for f in fs:
        pieces = []; j = 0
        for i in range(len(bps) + 1):
            if i > 0:
                while j < len(f.bps) and not (bps[i-1] < f.bps[j]): j += 1
            pieces.append(f.polys[j])
        out.append(pieces)
    return bps, out

def pw_add(f, g):
    bps, (pf, pg) = _refine([f, g])
    return PW(bps, [a + b for a, b in zip(pf, pg)]).normalize()

def pw_max_argmax(fs):
    """h = max(fs) and the argmax structure: list of (lo, hi, frozenset of indices) on (1, inf), lo/hi Alg or None"""
    bps, pieces = _refine(fs)
    ends = [None] + bps + [None]
    hb, hp, arg = [], [], []
    for i in range(len(bps) + 1):
        a, b = ends[i], ends[i+1]
        ps = [pc[i] for pc in pieces]
        cuts = set()
        for u in range(len(ps)):
            for v in range(u+1, len(ps)):
                D = ps[u] - ps[v]
                if not D.is_zero(): cuts.update(roots_in(D, a, b))
        cuts = [a] + sorted(cuts) + [b]
        for k in range(len(cuts) - 1):
            c = rational_between(cuts[k], cuts[k+1])
            vals = [peval(p, c) for p in ps]
            m = max(vals)
            S = frozenset(j for j in range(len(ps)) if vals[j] == m)
            best = ps[min(S)]
            if hp and cuts[k] is not None: hb.append(cuts[k])
            hp.append(best)
            if arg and arg[-1][2] == S: arg[-1] = (arg[-1][0], cuts[k+1], S)
            else: arg.append((cuts[k], cuts[k+1], S))
    return PW(hb, hp).normalize(), arg
