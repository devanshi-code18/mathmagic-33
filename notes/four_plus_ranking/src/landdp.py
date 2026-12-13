# landdp.py: independent ranking DP on truncated likelihood landscapes (no net-win vectors).
# State = (r, D) with D_s = (S* - S_s)/2 for the K! orders, orders with D_s >= r dropped (they can never become
# the strict maximum within r games), canonical under player relabelling and reversal.
# Value at ratio p:q = a:b is U = sum over leaves of a^(#steps raising S*) b^(#steps lowering S*);
# P_R = U(root) / (K! (a+b)^N).  Values can be tuples (several ratios) maximised lexicographically:
# lexmax((a1,b1),(a2,b2)) = best value at ratio 2 among strategies optimal at ratio 1.
import sys, itertools

def setup(K):
    perms = list(itertools.permutations(range(K)))
    idx = {s: i for i, s in enumerate(perms)}
    pairs = list(itertools.combinations(range(K), 2))
    sig = []
    for s in perms:
        pos = {x: r for r, x in enumerate(s)}
        sig.append(tuple(1 if pos[i] < pos[j] else -1 for (i, j) in pairs))
    group = []
    for pi in perms:
        for rev in (0, 1):
            img = []
            for s in perms:
                t = tuple(pi[x] for x in s)
                if rev: t = t[::-1]
                img.append(idx[t])
            group.append(img)       # order s -> order img[s]
    return perms, pairs, sig, group

class Solver:
    def __init__(self, K, ratios, mm=False):
        self.mm = mm; self.K = K; self.perms, self.pairs, self.sig, self.group = setup(K)
        self.NO = len(self.perms); self.ratios = ratios; self.memo = {}
        self.ginv = []
        for img in self.group:
            inv = [0] * self.NO
            for s, t in enumerate(img): inv[t] = s
            self.ginv.append(inv)
    def canon(self, D):
        return min(tuple(D[i] for i in inv) for inv in self.ginv)
    def child(self, D, r, m, o):
        # o = +1: first player of pair m wins
        sg = self.sig; up = any(D[s] == 0 and o * sg[s][m] > 0 for s in range(self.NO))
        delta = 1 if up else -1
        lim = r - 2  # relevant at r-1 iff D' <= r-2
        E = []
        for s in range(self.NO):
            x = D[s]
            if x < 0: E.append(-1); continue
            y = x + (delta - o * sg[s][m]) // 2
            E.append(y if y <= lim else -1)
        return delta, tuple(E)
    def U(self, D, r):
        if r == 0: return tuple(1 for _ in self.ratios)
        key = (r, D)
        v = self.memo.get(key)
        if v is not None: return v
        best = None
        moves = range(len(self.pairs))
        if self.mm:
            # min-margin moves from the window (orders dropped from the window have margin >= r; if every margin
            # is >= r only the leader is relevant and all moves have the same value)
            mg = []
            for m in moves:
                zp = any(D[s] == 0 and self.sig[s][m] > 0 for s in range(self.NO)); zn = any(D[s] == 0 and self.sig[s][m] < 0 for s in range(self.NO))
                if zp and zn: mg.append(0)
                else: mg.append(min([D[s] for s in range(self.NO) if D[s] >= 0 and (self.sig[s][m] > 0) != zp], default=10**9))
            mmv = min(mg); moves = [m for m in moves if mg[m] == mmv]
        for m in moves:
            tot = [0] * len(self.ratios)
            for o in (1, -1):
                delta, E = self.child(D, r, m, o)
                cv = self.U(self.canon(E), r - 1)
                for t, (a, b) in enumerate(self.ratios):
                    tot[t] += (a if delta > 0 else b) * cv[t]
            tot = tuple(tot)
            if best is None or tot > best: best = tot
        self.memo[key] = best
        return best
    def root(self, N):
        D0 = tuple(0 if N > 0 else -1 for _ in range(self.NO))
        return self.U(self.canon(D0), N)

if __name__ == '__main__':
    K = int(sys.argv[1]); N = int(sys.argv[2])
    mm = 'mm' in sys.argv[3:]
    ratios = [tuple(map(int, x.split(':'))) for x in sys.argv[3:] if x != 'mm']
    sys.setrecursionlimit(10000)
    S = Solver(K, ratios, mm)
    v = S.root(N)
    print('K', K, 'N', N, 'mm' if mm else 'all', 'ratios', ' '.join('%d:%d' % r for r in ratios), 'lexmax', ' '.join(map(str, v)), 'states', len(S.memo))
