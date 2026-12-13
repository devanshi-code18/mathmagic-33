import NoisyTournaments.P4.BBChecker

/-! Ranking, K = 7, N = 12: exact optimum from a branch-and-bound certificate (native evaluation). -/

namespace NoisyTournament.P4.BB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (M5's branch-and-bound memo, `data/bb/R_7_12.cert`, lines `r d_0 .. d_(NP-1)`). -/
def certR7_12 : String := include_str "../../../data/bb/R_7_12.cert"

/-- Certificate key levels `r = 2..12` (untrusted). -/
def levelsR7_12 : List KeyLevel :=
  certLevels 7 12 8 (canonKeySig 7 6 720) (parseCert 7 certR7_12)

/-- Native evaluation of the certificate checker. -/
theorem checkR7_12 :
    verifyBB 7 6 (canonSig 7 6 720) (phiRFast 7 (aboveTable 7))
      (fun r a => vbNat (aboveTable 7) (binomTable 12) r a) 4 levelsR7_12 [(12, 16678912)] = true := by
  native_decide

/-- `hDP 12 0 = 16678912` (ranking, K = 7). -/
theorem hDP_R7_12 : hDP (α := Equiv.Perm (Fin 7)) RankCorrect 12 (fun _ _ => 0) = 16678912 :=
  verifyBB_sound (K := 7) (canonSig_spec 7 6 720) (phiRFast_spec 7 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 12 r a ha hd) (by norm_num) (by norm_num) checkR7_12
    (12, 16678912) (by simp)

/-- **R(7,12) = 1042432/167403915 ≈ 0.006227047**, the optimum over all adaptive horizon-12 strategies. -/
theorem optR_7_12 : IsOptimalR (2 / 3 : ℚ) 7 12 (1042432 / 167403915 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 12
  rw [hDP_R7_12] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.BB
