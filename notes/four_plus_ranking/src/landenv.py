# landenv.py: independent all-p check. Same truncated-landscape states as landdp.py; the value of a state is a set
# of leaf-count polynomials F (F[i] = #leaves whose maximum likelihood order has i consistent games of the r left),
# whose pointwise maximum over w = p/q > 1 of G_F(w) = sum F[i] w^i is the optimum at every p.
# A candidate is dropped only when another candidate is >= it for all w > 1, decided exactly:
#   first-order stochastic dominance of tail sums, else an exact test (square-free decomposition + Sturm count).
# Root at N: p-independent iff one candidate dominates all others.
import sys, itertools
from fractions import Fraction
sys.path.insert(0, __import__('os').path.dirname(__file__))
from landdp import setup

def ptrim(a):
    while a and a[-1] == 0: a.pop()
    return a
def pmod(a, b):
    a = [Fraction(x) for x in a]
    while len(a) >= len(b) and a:
        c = a[-1] / b[-1]; sh = len(a) - len(b)
        for i in range(len(b)): a[sh + i] -= c * b[i]
        a.pop(); ptrim(a)
    return a
def pdiv(a, b):
    a = [Fraction(x) for x in a]; q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b) and a:
        c = a[-1] / b[-1]; sh = len(a) - len(b); q[sh] = c
        for i in range(len(b)): a[sh + i] -= c * b[i]
        a.pop(); ptrim(a)
    return q
def pder(a): return [i * a[i] for i in range(1, len(a))]
def pgcd(a, b):
    a = ptrim(list(a)); b = ptrim(list(b))
    while b: a, b = b, pmod(a, b)
    return [x / a[-1] for x in a]
def peval(a, x):
    v = 0
    for c in reversed(a): v = v * x + c
    return v
def sturm_count(a):
    """number of distinct real roots of square-free a in (1, inf)"""
    seq = [ptrim([Fraction(x) for x in a])]; seq.append(pder(seq[0]))
    while seq[-1]:
        r = pmod(seq[-2], seq[-1]); seq.append([-x for x in r])
    seq = [s for s in seq if s]
    def var(vals):
        vals = [v for v in vals if v != 0]; return sum(1 for i in range(len(vals) - 1) if (vals[i] > 0) != (vals[i + 1] > 0))
    at1 = [peval(s, 1) for s in seq]
    # at 1 a may vanish; use 1+ : sign of the first nonzero derivative-like value; simpler: shift by tiny via exact limit
    if at1[0] == 0:
        # root at 1 is excluded (open interval): divide out (w-1)
        q = pdiv(seq[0], [-1, 1]); return sturm_count(q)
    inf = [s[-1] for s in seq]
    return var(at1) - var(inf)
def ge_on(g, f):
    """exact: G_g(w) - G_f(w) >= 0 for all w > 1"""
    n = max(len(g), len(f)); h = [(g[i] if i < len(g) else 0) - (f[i] if i < len(f) else 0) for i in range(n)]
    h = ptrim(h)
    if not h: return True
    # tail-sum dominance (sufficient)
    T = 0; ok = True
    for i in range(len(h) - 1, -1, -1):
        T += h[i]
        if T < 0: ok = False; break
    if ok: return True
    if h[-1] < 0: return False
    # Yun square-free decomposition; h >= 0 on (1,inf) iff product of odd-multiplicity factors has no root there
    hf = [Fraction(x) for x in h]
    a = pgcd(hf, pder(hf)); b = pdiv(hf, a); c = pdiv(pder(hf), a); d = [x - y for x, y in itertools.zip_longest(c, pder(b), fillvalue=0)]
    d = ptrim(d); i = 1; odd = [Fraction(1)]
    while len(b) > 1:
        aa = pgcd(b, d) if d else b
        if i % 2 == 1:
            # multiply
            res = [Fraction(0)] * (len(odd) + len(aa) - 1)
            for x, u in enumerate(odd):
                for y, v in enumerate(aa): res[x + y] += u * v
            odd = res
        b2 = pdiv(b, aa); c2 = pdiv(d, aa) if d else [Fraction(0)]
        d = ptrim([x - y for x, y in itertools.zip_longest(c2, pder(b2), fillvalue=0)])
        b = b2; i += 1
    return sturm_count(odd) == 0

class EnvSolver:
    def __init__(self, K):
        self.K = K; self.perms, self.pairs, self.sig, self.group = setup(K)
        self.NO = len(self.perms); self.memo = {}; self.multi = 0
        self.ginv = []
        for img in self.group:
            inv = [0] * self.NO
            for s, t in enumerate(img): inv[t] = s
            self.ginv.append(inv)
    def canon(self, D): return min(tuple(D[i] for i in inv) for inv in self.ginv)
    def child(self, D, r, m, o):
        sg = self.sig; up = any(D[s] == 0 and o * sg[s][m] > 0 for s in range(self.NO))
        delta = 1 if up else -1; lim = r - 2; E = []
        for s in range(self.NO):
            x = D[s]
            if x < 0: E.append(-1); continue
            y = x + (delta - o * sg[s][m]) // 2
            E.append(y if y <= lim else -1)
        return delta, tuple(E)
    def V(self, D, r):
        if r == 0: return ((1,),)
        key = (r, D); v = self.memo.get(key)
        if v is not None: return v
        cands = set()
        for m in range(len(self.pairs)):
            parts = []
            for o in (1, -1):
                delta, E = self.child(D, r, m, o)
                sh = 1 if delta > 0 else 0
                parts.append([(0,) * sh + F + (0,) * (1 - sh) for F in self.V(self.canon(E), r - 1)])
            for F1 in parts[0]:
                for F2 in parts[1]:
                    cands.add(tuple(x + y for x, y in zip(F1, F2)))
        cands = list(cands); dead = [False] * len(cands)
        for a in range(len(cands)):
            for b in range(len(cands)):
                if a != b and not dead[a] and not dead[b] and ge_on(cands[b], cands[a]): dead[a] = True
        res = tuple(sorted(c for c, x in zip(cands, dead) if not x))
        if len(res) > 1: self.multi += 1
        self.memo[key] = res
        return res

if __name__ == '__main__':
    K = int(sys.argv[1]); Nmax = int(sys.argv[2]); sys.setrecursionlimit(10000)
    S = EnvSolver(K)
    for N in range(1, Nmax + 1):
        D0 = tuple(0 for _ in range(S.NO))
        R = S.V(S.canon(D0), N)
        dom = [c for c in R if all(ge_on(c, d) for d in R)]
        print('K', K, 'N', N, 'candidates', len(R), 'dominant', 'yes' if dom else 'NO', 'multi_states', S.multi, 'states', len(S.memo),
              '|', ' | '.join(' '.join(map(str, c)) for c in (dom[:1] if dom else R)), flush=True)
