# Weighted class bound: genie re-inserts the top player at position k with probability rho_k
# (rho_1 = A/(A+(K-1)B), rho_k = B/(A+(K-1)B) for k>=2). P(correct) <= max_policy E[max(rho_1, rho' 2^{max_z phi_z})].
import sys
from functools import lru_cache
from fractions import Fraction as F
K, N = int(sys.argv[1]), int(sys.argv[2])
def bound(A, B):
    @lru_cache(maxsize=None)
    def V(state, r):
        if r == 0:
            return max(A << N, B << (max(state) + N))
        best = 0
        for p in set(state):
            i = state.index(p)
            up = tuple(sorted(state[:i] + (p + 1,) + state[i+1:]))
            dn = tuple(sorted(state[:i] + (p - 1,) + state[i+1:]))
            v = V(up, r - 1) + 2 * V(dn, r - 1)
            if v > best: best = v
        return best
    v = V(tuple([0] * (K - 1)), N)
    return F(v, (A + (K - 1) * B) * 3**N * 2**N)
res = []
for A in [0, 1, 2, 3, 4, 6, 8]:
    b = bound(A, 4)
    res.append((b, A))
    print(f"K={K} N={N} rho1/rho'={A}/4 bound={float(b):.6f}")
print("best", min(res))
