# Root LP bound: max sum_j Y_j val_j  s.t.  sum_j Y_j h_j(u) = K! C(N,u) for all u, Y >= 0.
# Valid for every strategy: for each order s exactly C(N,u) leaves have u upsets; sum over s.
import sys, numpy as np
from math import comb, factorial
from scipy.optimize import linprog
from fractions import Fraction as F
K, N = int(sys.argv[1]), int(sys.argv[2])
rows = set()
for line in sys.stdin:
    rows.add(tuple(int(x) for x in line.split()))
rows = sorted(rows)
val = np.array([r[0] for r in rows], dtype=float)
H = np.array([r[1:] for r in rows], dtype=float).T   # (N+1) x m
b = np.array([factorial(K) * comb(N, u) for u in range(N + 1)], dtype=float)
sc = val.max()
res = linprog(-val / sc, A_eq=H, b_eq=b, bounds=(0, None), method='highs')
lp = -res.fun * sc
den = factorial(K) * 3**N
print(f"K={K} N={N} cols={len(rows)} LP={lp/den:.8f} status={res.status}")
lam = res.eqlin.marginals  # duals (for minimization of -val/sc)
np.save(f"lp_{sys.argv[3] if len(sys.argv)>3 else 'X'}_{K}_{N}.npy", -lam * sc)
