#!/usr/bin/env python3
"""Generate a branch-and-bound certificate module for ranking cell (K, N).
gen_bb.py K N value b sb par"""
import sys
from fractions import Fraction
from math import factorial
K, N, v, b, sb, par = map(int, sys.argv[1:7])
P = Fraction(v, factorial(K) * 3 ** N)
name = f"R{K}_{N}"
src = f'''import NoisyTournaments.P4.BBChecker

/-! Ranking, K = {K}, N = {N}: exact optimum from a branch-and-bound certificate (native evaluation). -/

namespace NoisyTournament.P4.BB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (M5's branch-and-bound memo, `data/bb/R_{K}_{N}.cert`, lines `r d_0 .. d_(NP-1)`). -/
def cert{name} : String := include_str "../../../data/bb/R_{K}_{N}.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tbl{name} : List (Array ℕ) := aboveTable {K}
def bt{name} : Array (Array ℕ) := binomTable {N}

/-- Certificate key levels `r = 2..{N}` (untrusted). -/
def levels{name} : List KeyLevel :=
  certLevels {K} {N} {sb} (canonKeySig {K} {b} 720) (parseCert {K} cert{name})

/-- Native evaluation of the certificate checker. -/
theorem check{name} :
    verifyBB {K} {b} (canonSig {K} {b} 720) (phiRFast {K} (aboveTable {K}))
      (vbNat (aboveTable {K}) (binomTable {N})) {par} levels{name} [({N}, {v})] = true := by
  native_decide

/-- `hDP {N} 0 = {v}` (ranking, K = {K}). -/
theorem hDP_{name} : hDP (α := Equiv.Perm (Fin {K})) RankCorrect {N} (fun _ _ => 0) = {v} :=
  verifyBB_sound (K := {K}) (canonSig_spec {K} {b} 720) (phiRFast_spec {K} (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) {N} r a ha hd) (by norm_num) (by norm_num) check{name}
    ({N}, {v}) (by simp)

/-- **R({K},{N}) = {P} ≈ {float(P):.9f}**, the optimum over all adaptive horizon-{N} strategies. -/
theorem optR_{K}_{N} : IsOptimalR (2 / 3 : ℚ) {K} {N} ({P.numerator} / {P.denominator} : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin {K})) RankCorrect (by norm_num) {N}
  rw [hDP_{name}] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.BB
'''
open(f'NoisyTournaments/P4/BB/{name}.lean', 'w').write(src)
print(name, v, P)
