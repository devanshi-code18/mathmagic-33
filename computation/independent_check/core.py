"""Exact DP for Math Magic #33 (noisy tournaments), independent verifier M2.

State = full game-count matrix c (c[i*K+j] = number of games i beat j).
Posterior is computed directly by Bayes from c:
    P(history | order s) = (2/3)^{a_s} (1/3)^{n-a_s} = 2^{a_s} / 3^n,
    a_s(c) = sum over (i, j) with i above j in s of c[i*K+j].
Integer value F(c, r) = max over adaptive schedules of r more games of
    sum over the 2^r outcome sequences h of  leaf(c + h),
    leaf_R(c) = max_s 2^{a_s(c)},  leaf_W(c) = max_x sum_{s: s[0]=x} 2^{a_s(c)}.
Then P(success, optimal, N games) = F(0, N) / (K! * 3^N).
Memo key: canonical form of c under player relabelling (S_K); for R also
under transpose (order reversal), which is a symmetry of the R objective only.
"""
import itertools
import math
from fractions import Fraction

import numpy as np


class Game:
    def __init__(self, K, obj, vec_levels=2):
        assert obj in ("R", "W")
        self.K, self.obj = K, obj
        self.orders = list(itertools.permutations(range(K)))  # s[0] = best
        self.nO = len(self.orders)
        self.blk = math.factorial(K - 1)  # lexicographic: block x has s[0] = x
        rank = np.empty((self.nO, K), dtype=np.int64)
        for idx, s in enumerate(self.orders):
            for pos, x in enumerate(s):
                rank[idx, x] = pos
        self.rank = rank
        self.pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
        self.P = len(self.pairs)
        # above[i*K+j][s] = 1 iff i is above j in order s
        self.above = np.zeros((K * K, self.nO), dtype=np.int64)
        for i in range(K):
            for j in range(K):
                if i != j:
                    self.above[i * K + j] = rank[:, i] < rank[:, j]
        # children increments, outcome-major per pair: row 2p = i beats j, 2p+1 = j beats i
        inc = []
        for (i, j) in self.pairs:
            inc.append(self.above[i * K + j])
            inc.append(self.above[j * K + i])
        self.inc = np.array(inc, dtype=np.int64)  # (2P, nO)
        self.vec_levels = vec_levels
        self.memo = {}
        self.ncanon = 0

    # ---------- posterior ----------
    def avec(self, c):
        return np.asarray(c, dtype=np.int64) @ self.above

    # ---------- leaf / bottom levels, vectorised over a batch of a-vectors ----------
    def v0(self, A):
        """A: (..., nO) int64 exponent vectors -> leaf weights (...,)"""
        if self.obj == "R":
            return np.left_shift(np.int64(1), A.max(axis=-1))
        E = np.left_shift(np.int64(1), A)
        sh = A.shape[:-1] + (self.K, self.blk)
        return E.reshape(sh).sum(axis=-1).max(axis=-1)

    def vr(self, A, r):
        """exact optimal F for r remaining games for each a-vector in batch A (m, nO)."""
        if r == 0:
            return self.v0(A)
        m = A.shape[0]
        ch = (A[:, None, :] + self.inc[None, :, :]).reshape(m * 2 * self.P, self.nO)
        v = self.vr(ch, r - 1).reshape(m, self.P, 2).sum(axis=2)
        return v.max(axis=1)

    def vr_choice(self, a, r):
        """values per pair (P,) for a single a-vector with r>=1 remaining."""
        ch = a[None, :] + self.inc
        return self.vr(ch, r - 1).reshape(self.P, 2).sum(axis=1)

    # ---------- canonical form ----------
    def _canon_one(self, c):
        K = self.K
        rng = range(K)
        col = [tuple(sorted((c[i * K + j], c[j * K + i]) for j in rng if j != i)) for i in rng]
        for _ in range(2):
            d = {v: n for n, v in enumerate(sorted(set(col)))}
            col0 = [d[v] for v in col]
            if len(d) == K:
                break
            col = [(col0[i], tuple(sorted((c[i * K + j], c[j * K + i], col0[j]) for j in rng if j != i)))
                   for i in rng]
        d = {v: n for n, v in enumerate(sorted(set(col)))}
        col0 = [d[v] for v in col]
        groups = []
        for g in range(len(d)):
            groups.append([i for i in rng if col0[i] == g])
        best = None
        for parts in itertools.product(*[itertools.permutations(g) for g in groups]):
            p = [x for part in parts for x in part]
            t = bytes(c[p[a] * K + p[b]] for a in rng for b in rng)
            if best is None or t < best:
                best = t
        return best

    def canon(self, c):
        self.ncanon += 1
        b = self._canon_one(c)
        if self.obj == "R":
            K = self.K
            ct = tuple(c[j * K + i] for i in range(K) for j in range(K))
            b2 = self._canon_one(ct)
            if b2 < b:
                b = b2
        return b

    # ---------- main DP ----------
    def F(self, c, r):
        """c: tuple of K*K counts. exact integer optimum."""
        if r <= self.vec_levels:
            return int(self.vr(self.avec(c)[None, :], r)[0])
        key = (self.canon(c), r)
        v = self.memo.get(key)
        if v is not None:
            return v
        K = self.K
        best = -1
        cl = list(c)
        for (i, j) in self.pairs:
            cl[i * K + j] += 1
            v1 = self.F(tuple(cl), r - 1)
            cl[i * K + j] -= 1
            cl[j * K + i] += 1
            v2 = self.F(tuple(cl), r - 1)
            cl[j * K + i] -= 1
            if v1 + v2 > best:
                best = v1 + v2
        self.memo[key] = best
        return best

    def pair_values(self, c, r):
        """exact value of each first pair from state c with r remaining (r>=1)."""
        if r <= self.vec_levels + 1:
            return [int(x) for x in self.vr_choice(self.avec(c), r)]
        K = self.K
        out = []
        cl = list(c)
        for (i, j) in self.pairs:
            cl[i * K + j] += 1
            v1 = self.F(tuple(cl), r - 1)
            cl[i * K + j] -= 1
            cl[j * K + i] += 1
            v2 = self.F(tuple(cl), r - 1)
            cl[j * K + i] -= 1
            out.append(v1 + v2)
        return out

    def solve(self, N):
        c0 = tuple([0] * (self.K * self.K))
        num = self.F(c0, N)
        return num, Fraction(num, math.factorial(self.K) * 3 ** N)

    def best_guess(self, c):
        a = self.avec(c)
        if self.obj == "R":
            return list(self.orders[int(np.argmax(a))])
        E = np.left_shift(np.int64(1), a).reshape(self.K, self.blk).sum(axis=1)
        return int(np.argmax(E))
