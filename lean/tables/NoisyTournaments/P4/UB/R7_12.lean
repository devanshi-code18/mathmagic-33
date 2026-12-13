import NoisyTournaments.P4.UBChecker

/-! Ranking, K = 7, N = 12: exact optimum = upper-bound certificate + explicit strategy
(native evaluation). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (minimal upper-bound certificate from M5's branch and bound, `data/ub/R_7_12.cert`). -/
def certR7_12 : String := include_str "../../../data/ub/R_7_12.cert"

/-- Certificate key levels `r = 2..12` (untrusted). -/
def levelsR7_12 : List KeyLevel :=
  certLevels 7 12 8 (canonKeySig 7 6 720) (parseCert 7 certR7_12)

/-- Native evaluation of the upper-bound certificate. -/
theorem checkR7_12 :
    verifyU 7 6 (canonSig 7 6 720) (phiRFast 7 (aboveTable 7))
      (fun r a => vbNat (aboveTable 7) (binomTable 12) r a) 4 levelsR7_12 [(12, 16678912)] = true := by
  native_decide

/-- `hDP 12 0 ≤ 16678912` (ranking, K = 7). -/
theorem hubR7_12 : hDP (α := Equiv.Perm (Fin 7)) RankCorrect 12 (fun _ _ => 0) ≤ 16678912 :=
  verifyU_sound (K := 7) (canonSig_spec 7 6 720) (phiRFast_spec 7 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 12 r a ha hd) (by norm_num) (by norm_num) checkR7_12
    (12, 16678912) (by simp)

/-- Strategy game codes (M5 branch-and-bound optimal tree, `data/vb/R_7_12.dat`). -/
def dataR7_12 : String := include_str "../../../data/vb/R_7_12.dat"

/-- The explicit strategy. -/
def stratR7_12 : Strategy 7 (Equiv.Perm (Fin 7)) 12 :=
  decodeR 7 (by norm_num) dataR7_12.toUTF8 6 12 0 (zeroSt 7)

/-- Native evaluation of the strategy's exact integer value. -/
theorem valR7_12 : hStratValAPar (leafRgFast 7) 6 stratR7_12 (zeroSt 7) = 16678912 := by
  native_decide

/-- **R(7,12) = 1042432/167403915 ≈ 0.006227047**, the optimum over all adaptive horizon-12 strategies. -/
theorem optR_7_12 : IsOptimalR (2 / 3 : ℚ) 7 12 (1042432 / 167403915 : ℚ) := by
  have h := isOptimalR_of_ub (K := 7) (N := 12) (by norm_num) 16678912 hubR7_12 stratR7_12
    (successR_decodeR _ _ _ _ _ valR7_12)
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
