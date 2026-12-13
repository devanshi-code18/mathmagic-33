"""Exhaustive liar check of the referee's own R policy (adjacent min-margin, tie leftmost/rightmost).
For each N: minimum number of upsets on a path whose final order is wrong (over all K! starts, truth=identity).
Theorem (T3 corollary): error needs K*U >= N-L+1, i.e. U >= ceil((N-L+1)/K)."""
import sys, itertools
from math import comb
from policies import make_idx, r_step
K = int(sys.argv[1]); emax = int(sys.argv[2]); tie = sys.argv[3] if len(sys.argv) > 3 else 'left'
L = comb(K, 2); idx = make_idx(K); ident = tuple(range(K))
Nmax = K * emax + L
st = {}
for pi in itertools.permutations(range(K)):
    st[(pi, (0,) * L)] = 0
for N in range(Nmax + 1):
    errmin = min([u for (pi, x), u in st.items() if pi != ident], default=None)
    bound = max(0, -(-(N - L + 1) // K))
    flag = ''
    if errmin is not None and errmin < bound: flag = 'VIOLATION'
    print(N, len(st), 'min_upsets_on_error=', errmin, 'theorem_lower=', bound, flag, flush=True)
    if N == Nmax: break
    new = {}
    for (pi, x), u in st.items():
        for bw in (True, False):
            nu = u + (0 if bw else 1)
            if nu > emax: continue
            npi, nx, _ = r_step(pi, x, idx, tie, bw)
            k = (npi, nx)
            if k not in new or new[k] > nu: new[k] = nu
    st = new
