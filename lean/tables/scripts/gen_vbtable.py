#!/usr/bin/env python3
"""VB attainment for ranking cells already in LA's verified extension tables.
gen_vbtable.py out.lean module:K:N ..."""
import sys
from fractions import Fraction
from math import comb, factorial
def topsum_int(c, N, m):
    s = 0; rem = m
    for j in range(N + 1):
        t = min(c * comb(N, j), rem); s += t * 2 ** (N - j); rem -= t
    return s
out = sys.argv[1]
cells = [x.split(':') for x in sys.argv[2:]]
mods = sorted(set(c[0] for c in cells))
L = ["import NoisyTournaments.P4.VBStrat"] + ["import NoisyTournaments.Tables.Ext." + m for m in mods]
L.append("\n/-! Ranking cells of LA's verified tables where the optimum equals the volume bound (kernel VB value). -/\n")
L.append("namespace NoisyTournament.P4.VB\n\nopen NoisyTournament NoisyTournament.Impl\n")
for m, K, N in cells:
    K, N = int(K), int(N)
    n = topsum_int(factorial(K), N, 2 ** N)
    P = Fraction(n, factorial(K) * 3 ** N)
    L.append(f'''/-- The volume bound at R({K},{N}) equals `{n}/({K}! 3^{N})` (kernel). -/
theorem vbR{K}_{N} : (((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N})
    = ({P.numerator} / {P.denominator} : ℚ) := by
  rw [vbR_value (n := {n}) (by decide)]
  norm_num [Nat.factorial]

/-- VB attained at R({K},{N}) = {P}: the optimum (LA's table `Tables.Ext.optR_{K}_{N}`) equals the volume bound. -/
theorem vbAttainedR_{K}_{N} : IsOptimalR (2 / 3 : ℚ) {K} {N}
    ((((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N})) := by
  rw [vbR{K}_{N}]; exact Tables.Ext.optR_{K}_{N}
''')
L.append("end NoisyTournament.P4.VB\n")
open(out, 'w').write('\n'.join(L))
print('wrote', out)
