import NoisyTournaments.P4.UBChecker
import P4PKernel

/-! Ranking, K = 7, N = 17: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_7_17.fcert`, fixed-width format). -/
def certR7_17 : String := include_str "../../../data/ub/R_7_17.fcert"

/-- Above-index table and binomial table, as constants (built once). -/
def tblR7_17 : List (Array ℕ) := aboveTable 7
def btR7_17 : Array (Array ℕ) := binomTable 17

/-- Certificate key levels `r = 2..17` (untrusted). -/
def levelsR7_17 : List KeyLevel :=
  certLevels 7 17 18 (canonKeySig 7 6 720) (parseCertFixed 7 certR7_17)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR7_17 :
    verifyU 7 6 (canonSig 7 6 720) (phiRFast 7 (aboveTable 7))
      (vbNat (aboveTable 7) (binomTable 17)) 64 levelsR7_17 [(17, 7109345280)] = true := by
  native_decide

/-- `hDP 17 0 ≤ 7109345280` (ranking, K = 7). -/
theorem hubR7_17 : hDP (α := Equiv.Perm (Fin 7)) RankCorrect 17 (fun _ _ => 0) ≤ 7109345280 :=
  verifyU_sound (K := 7) (canonSig_spec 7 6 720) (phiRFast_spec 7 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 17 r a ha hd) (by norm_num) (by norm_num) checkR7_17
    (17, 7109345280) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_7_17.dat`). -/
def dataR7_17 : String := include_str "../../../data/vb/R_7_17.dat"

/-- The explicit strategy. -/
def stratR7_17 : Strategy 7 (Equiv.Perm (Fin 7)) 17 :=
  decodeR 7 (by norm_num) dataR7_17.toUTF8 11 17 0 (zeroSt 7)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR7_17 : hStratValAPar (leafRgFast 7) 11 stratR7_17 (zeroSt 7) = 7109345280 := by
  native_decide

/-- **R(7,17) = 29622272/2711943423 ≈ 0.010922895**, the optimum over all adaptive horizon-17 strategies. -/
theorem optR_7_17 : IsOptimalR (2 / 3 : ℚ) 7 17 (29622272 / 2711943423 : ℚ) := by
  have h := isOptimalR_of_ub (K := 7) (N := 17) (by norm_num) 7109345280 hubR7_17 stratR7_17
    (successR_decodeR _ _ _ _ _ valR7_17)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
