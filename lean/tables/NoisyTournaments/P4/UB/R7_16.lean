import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 7, N = 16: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_7_16.cert`). -/
def certR7_16 : String := include_str "../../../data/ub/R_7_16.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR7_16 : List (Array ℕ) := aboveTable 7
def btR7_16 : Array (Array ℕ) := binomTable 16

/-- Certificate key levels `r = 2..16` (untrusted). -/
def levelsR7_16 : List KeyLevel :=
  certLevels 7 16 16 (canonKeySig 7 6 720) (parseCert 7 certR7_16)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR7_16 :
    verifyU 7 6 (canonSig 7 6 720) (phiRFast 7 (aboveTable 7))
      (vbNat (aboveTable 7) (binomTable 16)) 32 levelsR7_16 [(16, 2200698880)] = true := by
  native_decide

/-- `hDP 16 0 ≤ 2200698880` (ranking, K = 7). -/
theorem hubR7_16 : hDP (α := Equiv.Perm (Fin 7)) RankCorrect 16 (fun _ _ => 0) ≤ 2200698880 :=
  verifyU_sound (K := 7) (canonSig_spec 7 6 720) (phiRFast_spec 7 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 16 r a ha hd) (by norm_num) (by norm_num) checkR7_16
    (16, 2200698880) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_7_16.dat`). -/
def dataR7_16 : String := include_str "../../../data/vb/R_7_16.dat"

/-- The explicit strategy. -/
def stratR7_16 : Strategy 7 (Equiv.Perm (Fin 7)) 16 :=
  decodeR 7 (by norm_num) dataR7_16.toUTF8 10 16 0 (zeroSt 7)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR7_16 : hStratValAPar (leafRgFast 7) 10 stratR7_16 (zeroSt 7) = 2200698880 := by
  native_decide

/-- **R(7,16) = 27508736/2711943423 ≈ 0.010143551**, the optimum over all adaptive horizon-16 strategies. -/
theorem optR_7_16 : IsOptimalR (2 / 3 : ℚ) 7 16 (27508736 / 2711943423 : ℚ) := by
  have h := isOptimalR_of_ub (K := 7) (N := 16) (by norm_num) 2200698880 hubR7_16 stratR7_16
    (successR_decodeR _ _ _ _ _ valR7_16)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
