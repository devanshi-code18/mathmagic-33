#!/usr/bin/env python3
"""Upper-bound certificate + explicit strategy module for ranking cell (K, N).
gen_ub.py K N value b sb par"""
import sys
from fractions import Fraction
from math import factorial
K, N, v, b, sb, par = map(int, sys.argv[1:7])
P = Fraction(v, factorial(K) * 3 ** N)
spar = max(0, N - 6)
name = f"R{K}_{N}"
src = f'''import NoisyTournaments.P4.UBChecker

/-! Ranking, K = {K}, N = {N}: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_{K}_{N}.cert`). -/
def cert{name} : String := include_str "../../../data/ub/R_{K}_{N}.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tbl{name} : List (Array ℕ) := aboveTable {K}
def bt{name} : Array (Array ℕ) := binomTable {N}

/-- Certificate key levels `r = 2..{N}` (untrusted). -/
def levels{name} : List KeyLevel :=
  certLevels {K} {N} {sb} (canonKeySig {K} {b} 720) (parseCert {K} cert{name})

/-- Native evaluation of the upper-bound certificate. -/
theorem check{name} :
    verifyU {K} {b} (canonSig {K} {b} 720) (phiRFast {K} (aboveTable {K}))
      (vbNat (aboveTable {K}) (binomTable {N})) {par} levels{name} [({N}, {v})] = true := by
  native_decide

/-- `hDP {N} 0 ≤ {v}` (ranking, K = {K}). -/
theorem hub{name} : hDP (α := Equiv.Perm (Fin {K})) RankCorrect {N} (fun _ _ => 0) ≤ {v} :=
  verifyU_sound (K := {K}) (canonSig_spec {K} {b} 720) (phiRFast_spec {K} (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) {N} r a ha hd) (by norm_num) (by norm_num) check{name}
    ({N}, {v}) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_{K}_{N}.dat`). -/
def data{name} : String := include_str "../../../data/vb/R_{K}_{N}.dat"

/-- The explicit strategy. -/
def strat{name} : Strategy {K} (Equiv.Perm (Fin {K})) {N} :=
  decodeR {K} (by norm_num) data{name}.toUTF8 {spar} {N} 0 (zeroSt {K})

/-- Native evaluation of the strategy's exact integer value. -/
theorem val{name} : hStratValAPar (leafRgFast {K}) {spar} strat{name} (zeroSt {K}) = {v} := by
  native_decide

/-- **R({K},{N}) = {P} ≈ {float(P):.9f}**, the optimum over all adaptive horizon-{N} strategies. -/
theorem optR_{K}_{N} : IsOptimalR (2 / 3 : ℚ) {K} {N} ({P.numerator} / {P.denominator} : ℚ) := by
  have h := isOptimalR_of_ub (K := {K}) (N := {N}) (by norm_num) {v} hub{name} strat{name}
    (successR_decodeR _ _ _ _ _ val{name})
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
'''
open(f'NoisyTournaments/P4/UB/{name}.lean', 'w').write(src)
print(name, v, P)
