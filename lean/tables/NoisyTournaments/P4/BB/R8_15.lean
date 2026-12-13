import NoisyTournaments.P4.BBChecker

/-! Ranking, K = 8, N = 15: exact optimum from a branch-and-bound certificate (native evaluation). -/

namespace NoisyTournament.P4.BB

open NoisyTournament NoisyTournament.Impl

/-- Certificate states (M5's branch-and-bound memo, `data/bb/R_8_15.cert`, lines `r d_0 .. d_(NP-1)`). -/
def certR8_15 : String := include_str "../../../data/bb/R_8_15.cert"

/-- Certificate key levels `r = 2..15` (untrusted). -/
def levelsR8_15 : List KeyLevel :=
  certLevels 8 15 12 (canonKeySig 8 6 720) (parseCert 8 certR8_15)

/-- Native evaluation of the certificate checker. -/
theorem checkR8_15 :
    verifyBB 8 6 (canonSig 8 6 720) (phiRFast 8 (aboveTable 8))
      (fun r a => vbNat (aboveTable 8) (binomTable 15) r a) 16 levelsR8_15 [(15, 1069547520)] = true := by
  native_decide

/-- `hDP 15 0 = 1069547520` (ranking, K = 8). -/
theorem hDP_R8_15 : hDP (α := Equiv.Perm (Fin 8)) RankCorrect 15 (fun _ _ => 0) = 1069547520 :=
  verifyBB_sound (K := 8) (canonSig_spec 8 6 720) (phiRFast_spec 8 (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) 15 r a ha hd) (by norm_num) (by norm_num) checkR8_15
    (15, 1069547520) (by simp)

/-- **R(8,15) = 557056/301327047 ≈ 0.001848676**, the optimum over all adaptive horizon-15 strategies. -/
theorem optR_8_15 : IsOptimalR (2 / 3 : ℚ) 8 15 (557056 / 301327047 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 8)) RankCorrect (by norm_num) 15
  rw [hDP_R8_15] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.BB
