#!/usr/bin/env python3
"""Generate a VB-attainment module for ranking cell (K, N) from data/vb/R_K_N.dat.
gen_vb.py K N"""
import sys
from fractions import Fraction
from math import comb, factorial
sys.path.insert(0, '/home/devanshijain/p4/vbdata')
K, N = int(sys.argv[1]), int(sys.argv[2])
def topsum_int(c, N, m):
    s = 0; rem = m
    for j in range(N + 1):
        t = min(c * comb(N, j), rem); s += t * 2 ** (N - j); rem -= t
    return s
n = topsum_int(factorial(K), N, 2 ** N)
P = Fraction(n, factorial(K) * 3 ** N)
par = max(0, N - 6)
name = f"R{K}_{N}"
src = f'''import NoisyTournaments.P4.VBStrat

/-! Ranking, K = {K}, N = {N}: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_{K}_{N}.dat`). -/
def data{name} : String := include_str "../../../data/vb/R_{K}_{N}.dat"

/-- The explicit strategy: full depth-{N} tree decoded from `data{name}`, leaf guesses by `guessR`. -/
def strat{name} : Strategy {K} (Equiv.Perm (Fin {K})) {N} :=
  decodeR {K} (by norm_num) data{name}.toUTF8 {par} {N} 0 (zeroSt {K})

/-- Native evaluation of the strategy's exact integer value (units `1/({K}! 3^{N})`). -/
theorem val{name} : hStratValAPar (leafRgFast {K}) {par} strat{name} (zeroSt {K}) = {n} := by
  native_decide

/-- The volume bound `(1/{K}!) topSum(2/3, {K}!, {N}, 2^{N})` equals `{n}/({K}! 3^{N})` (kernel). -/
theorem vb{name} : (((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N})
    = ({P.numerator} / {P.denominator} : ℚ) := by
  rw [vbR_value (n := {n}) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem success{name} : successR (2 / 3 : ℚ) strat{name} = ({P.numerator} / {P.denominator} : ℚ) := by
  rw [strat{name}, successR_decodeR _ _ _ _ _ val{name}]
  norm_num [Nat.factorial]

/-- **R({K},{N}) = {P} ≈ {float(P):.9f}**, the optimum over all adaptive horizon-{N} strategies,
and it equals the volume bound. -/
theorem optR_{K}_{N} : IsOptimalR (2 / 3 : ℚ) {K} {N} ({P.numerator} / {P.denominator} : ℚ) :=
  isOptimalR_of_vb strat{name} _ success{name} vb{name}

/-- VB attained at R({K},{N}): the optimum equals the volume bound. -/
theorem vbAttainedR_{K}_{N} : IsOptimalR (2 / 3 : ℚ) {K} {N}
    ((((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N})) := by
  rw [vb{name}]; exact optR_{K}_{N}

end NoisyTournament.P4.VB
'''
open(f'NoisyTournaments/P4/VB/{name}.lean', 'w').write(src)
print(name, n, P)
