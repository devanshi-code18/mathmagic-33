import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 6, N = 14: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_6_14.cert`). -/
def certR6_14 : String := include_str "../../../data/ub/R_6_14.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR6_14 : List (Array ℕ) := aboveTable 6
def btR6_14 : Array (Array ℕ) := binomTable 14

/-- Certificate key levels `r = 2..14` (untrusted). -/
def levelsR6_14 : List KeyLevel :=
  certLevels 6 14 12 (canonKeySig 6 6 720) (parseCert 6 certR6_14)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR6_14 :
    verifyU 6 6 (canonSig 6 6 720) (phiRFast 6 (aboveTable 6))
      (vbNat (aboveTable 6) (binomTable 14)) 64 levelsR6_14 [(14, 111738880)] = true := by
  native_decide

/-- `hDP 14 0 ≤ 111738880` (ranking, K = 6). -/
theorem hubR6_14 : hDP (α := Equiv.Perm (Fin 6)) RankCorrect 14 (fun _ _ => 0) ≤ 111738880 :=
  verifyU_sound (K := 6) (canonSig_spec 6 6 720) (phiRFast_spec 6 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 14 r a ha hd) (by norm_num) (by norm_num) checkR6_14
    (14, 111738880) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_6_14.dat`). -/
def dataR6_14 : String := include_str "../../../data/vb/R_6_14.dat"

/-- The explicit strategy. -/
def stratR6_14 : Strategy 6 (Equiv.Perm (Fin 6)) 14 :=
  decodeR 6 (by norm_num) dataR6_14.toUTF8 8 14 0 (zeroSt 6)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR6_14 : hStratValAPar (leafRgFast 6) 8 stratR6_14 (zeroSt 6) = 111738880 := by
  native_decide

/-- **R(6,14) = 1396736/43046721 ≈ 0.032446978**, the optimum over all adaptive horizon-14 strategies. -/
theorem optR_6_14 : IsOptimalR (2 / 3 : ℚ) 6 14 (1396736 / 43046721 : ℚ) := by
  have h := isOptimalR_of_ub (K := 6) (N := 14) (by norm_num) 111738880 hubR6_14 stratR6_14
    (successR_decodeR _ _ _ _ _ valR6_14)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
