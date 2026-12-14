import NoisyTournaments.P4.UBChecker
import P4PKernel

/-! Ranking, K = 6, N = 18: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_6_18.fcert`, fixed-width format). -/
def certR6_18 : String := include_str "../../../data/ub/R_6_18.fcert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR6_18 : List (Array ℕ) := aboveTable 6
def btR6_18 : Array (Array ℕ) := binomTable 18

/-- Certificate key levels `r = 2..18` (untrusted). -/
def levelsR6_18 : List KeyLevel :=
  certLevels 6 18 18 (canonKeySig 6 6 720) (parseCertFixed 6 certR6_18)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR6_18 :
    verifyU 6 6 (canonSig 6 6 720) (phiRFast 6 (aboveTable 6))
      (vbNat (aboveTable 6) (binomTable 18)) 64 levelsR6_18 [(18, 13159759872)] = true := by
  native_decide

/-- `hDP 18 0 ≤ 13159759872` (ranking, K = 6). -/
theorem hubR6_18 : hDP (α := Equiv.Perm (Fin 6)) RankCorrect 18 (fun _ _ => 0) ≤ 13159759872 :=
  verifyU_sound (K := 6) (canonSig_spec 6 6 720) (phiRFast_spec 6 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 18 r a ha hd) (by norm_num) (by norm_num) checkR6_18
    (18, 13159759872) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_6_18.dat`). -/
def dataR6_18 : String := include_str "../../../data/vb/R_6_18.dat"

/-- The explicit strategy. -/
def stratR6_18 : Strategy 6 (Equiv.Perm (Fin 6)) 18 :=
  decodeR 6 (by norm_num) dataR6_18.toUTF8 12 18 0 (zeroSt 6)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR6_18 : hStratValAPar (leafRgFast 6) 12 stratR6_18 (zeroSt 6) = 13159759872 := by
  native_decide

/-- **R(6,18) = 274161664/5811307335 ≈ 0.047177278**, the optimum over all adaptive horizon-18 strategies. -/
theorem optR_6_18 : IsOptimalR (2 / 3 : ℚ) 6 18 (274161664 / 5811307335 : ℚ) := by
  have h := isOptimalR_of_ub (K := 6) (N := 18) (by norm_num) 13159759872 hubR6_18 stratR6_18
    (successR_decodeR _ _ _ _ _ valR6_18)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
