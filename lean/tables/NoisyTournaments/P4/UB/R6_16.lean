import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 6, N = 16: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_6_16.cert`). -/
def certR6_16 : String := include_str "../../../data/ub/R_6_16.cert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR6_16 : List (Array ℕ) := aboveTable 6
def btR6_16 : Array (Array ℕ) := binomTable 16

/-- Certificate key levels `r = 2..16` (untrusted). -/
def levelsR6_16 : List KeyLevel :=
  certLevels 6 16 14 (canonKeySig 6 6 720) (parseCert 6 certR6_16)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR6_16 :
    verifyU 6 6 (canonSig 6 6 720) (phiRFast 6 (aboveTable 6))
      (vbNat (aboveTable 6) (binomTable 16)) 64 levelsR6_16 [(16, 1234894848)] = true := by
  native_decide

/-- `hDP 16 0 ≤ 1234894848` (ranking, K = 6). -/
theorem hubR6_16 : hDP (α := Equiv.Perm (Fin 6)) RankCorrect 16 (fun _ _ => 0) ≤ 1234894848 :=
  verifyU_sound (K := 6) (canonSig_spec 6 6 720) (phiRFast_spec 6 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 16 r a ha hd) (by norm_num) (by norm_num) checkR6_16
    (16, 1234894848) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_6_16.dat`). -/
def dataR6_16 : String := include_str "../../../data/vb/R_6_16.dat"

/-- The explicit strategy. -/
def stratR6_16 : Strategy 6 (Equiv.Perm (Fin 6)) 16 :=
  decodeR 6 (by norm_num) dataR6_16.toUTF8 10 16 0 (zeroSt 6)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR6_16 : hStratValAPar (leafRgFast 6) 10 stratR6_16 (zeroSt 6) = 1234894848 := by
  native_decide

/-- **R(6,16) = 25726976/645700815 ≈ 0.039843493**, the optimum over all adaptive horizon-16 strategies. -/
theorem optR_6_16 : IsOptimalR (2 / 3 : ℚ) 6 16 (25726976 / 645700815 : ℚ) := by
  have h := isOptimalR_of_ub (K := 6) (N := 16) (by norm_num) 1234894848 hubR6_16 stratR6_16
    (successR_decodeR _ _ _ _ _ valR6_16)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
