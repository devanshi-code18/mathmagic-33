import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 6, N = 13: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_6_13.cert`). -/
def certR6_13 : String := include_str "../../../data/ub/R_6_13.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR6_13 : List (Array ℕ) := aboveTable 6
def btR6_13 : Array (Array ℕ) := binomTable 13

/-- Certificate key levels `r = 2..13` (untrusted). -/
def levelsR6_13 : List KeyLevel :=
  certLevels 6 13 12 (canonKeySig 6 6 720) (parseCert 6 certR6_13)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR6_13 :
    verifyU 6 6 (canonSig 6 6 720) (phiRFast 6 (aboveTable 6))
      (vbNat (aboveTable 6) (binomTable 13)) 64 levelsR6_13 [(13, 34504704)] = true := by
  native_decide

/-- `hDP 13 0 ≤ 34504704` (ranking, K = 6). -/
theorem hubR6_13 : hDP (α := Equiv.Perm (Fin 6)) RankCorrect 13 (fun _ _ => 0) ≤ 34504704 :=
  verifyU_sound (K := 6) (canonSig_spec 6 6 720) (phiRFast_spec 6 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 13 r a ha hd) (by norm_num) (by norm_num) checkR6_13
    (13, 34504704) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_6_13.dat`). -/
def dataR6_13 : String := include_str "../../../data/vb/R_6_13.dat"

/-- The explicit strategy. -/
def stratR6_13 : Strategy 6 (Equiv.Perm (Fin 6)) 13 :=
  decodeR 6 (by norm_num) dataR6_13.toUTF8 7 13 0 (zeroSt 6)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR6_13 : hStratValAPar (leafRgFast 6) 7 stratR6_13 (zeroSt 6) = 34504704 := by
  native_decide

/-- **R(6,13) = 26624/885735 ≈ 0.030058652**, the optimum over all adaptive horizon-13 strategies. -/
theorem optR_6_13 : IsOptimalR (2 / 3 : ℚ) 6 13 (26624 / 885735 : ℚ) := by
  have h := isOptimalR_of_ub (K := 6) (N := 13) (by norm_num) 34504704 hubR6_13 stratR6_13
    (successR_decodeR _ _ _ _ _ valR6_13)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
