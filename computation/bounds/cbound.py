# Class bound for W. Group orders into classes {s_z(sigma)}: z lifted to the top of a reference order sigma.
# P(l|s_z) = P(l|sigma) 2^{phi_z}, phi_z = (#z beat players above z in sigma) - (#players above z beat z).
# P(correct) = (1/K) avg_sigma sum_z P(guess z | s_z) <= (1/K) max over sigma-aware testing policies E_sigma[2^{max(0,max_z phi_z)}].
# Each game tests its lower player: lower player wins w.p. 1/3.
import sys
from functools import lru_cache
from fractions import Fraction as F
K, N = int(sys.argv[1]), int(sys.argv[2])
@lru_cache(maxsize=None)
def V(state, r):   # state: sorted tuple of phi values? need (U,L) only via phi = U-L; value depends on phi only
    if r == 0:
        return 1 << max(0, max(state))
    best = 0
    for p in set(state):
        i = state.index(p)
        up = tuple(sorted(state[:i] + (p + 1,) + state[i+1:]))
        dn = tuple(sorted(state[:i] + (p - 1,) + state[i+1:]))
        v = V(up, r - 1) + 2 * V(dn, r - 1)
        if v > best: best = v
    return best
v = V(tuple([0] * (K - 1)), N)
cb = F(v, K * 3**N)
print(f"W K={K} N={N} classbound={cb} = {float(cb):.6f} states={V.cache_info().currsize}")
