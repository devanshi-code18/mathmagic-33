#!/usr/bin/env python3
"""Below-VB corollaries for exact ranking cells proved in NoisyTournaments/P4/UB.
gen_belowvb.py K:N:v ..."""
import sys
from fractions import Fraction
from math import comb, factorial
def topsum_int(c, N, m):
    s = 0; rem = m
    for j in range(N + 1):
        t = min(c * comb(N, j), rem); s += t * 2 ** (N - j); rem -= t
    return s
cells = [tuple(map(int, x.split(':'))) for x in sys.argv[1:]]
L = ["import NoisyTournaments.P4.UB.R%d_%d" % (K, N) for K, N, v in cells]
L.append("\n/-! Exact ranking optima strictly below the volume bound (corollaries of `P4.UB.optR_K_N`; VB values kernel). -/\n")
L.append("namespace NoisyTournament.P4.UB\n\nopen NoisyTournament NoisyTournament.Impl\n")
for K, N, v in cells:
    vb = topsum_int(factorial(K), N, 2 ** N)
    assert v < vb
    P = Fraction(v, factorial(K) * 3 ** N); Q = Fraction(vb, factorial(K) * 3 ** N)
    L.append(f'''/-- R({K},{N}) = {P} < VB = {Q}. -/
theorem belowVB_R_{K}_{N} : IsOptimalR (2 / 3 : ℚ) {K} {N} ({P.numerator} / {P.denominator} : ℚ) ∧
    ({P.numerator} / {P.denominator} : ℚ)
      < (((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N}) := by
  refine ⟨optR_{K}_{N}, ?_⟩
  rw [vbR_value (n := {vb}) (by decide)]
  norm_num [Nat.factorial]
''')
L.append("end NoisyTournament.P4.UB\n")
open('NoisyTournaments/P4/UB/BelowVB.lean', 'w').write('\n'.join(L))
print('ok', len(cells))
