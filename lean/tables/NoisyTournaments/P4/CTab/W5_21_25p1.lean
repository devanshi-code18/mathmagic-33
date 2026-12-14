import NoisyTournaments.P4.CChecker

/-! Verified table (compact checker): objective W, K = 5, N ∈ [21, 23, 25] (p = 2/3, native evaluation). -/

namespace NoisyTournament.P4.CTab

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_21_25p1 : List (ℕ × ℕ) := [(21, 819792289280), (23, 7620356862976), (25, 70623733012480)]

/-- Key levels of the forward pass (untrusted), roots [25]. -/
def levelsW5_21_25p1 : List KeyLevel := buildKeyLevels 5 6 1 32 32768 (fun _ => 20) (canonKeySig 5 6 720) [25]

/-- Native evaluation of the compact checker. -/
theorem checkW5_21_25p1 :
    verifyRootsC 5 6 1 (phiFast 5 (groupsW 5)) (canonSig 5 6 720) 512 levelsW5_21_25p1 valsW5_21_25p1 = true := by
  native_decide

/-- Table check: every listed `hDP` value is exact. -/
theorem hDP_W5_21_25p1 : ∀ nv ∈ valsW5_21_25p1,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsC_sound (K := 5) WinnerCorrect (canonSig_spec 5 6 720) hDP_relabel_W (by norm_num) (by norm_num) (phiFast_spec 5 (by norm_num)) checkW5_21_25p1

/-- W(5,21) = 20494807232/31381059609 ≈ 0.653094812. -/
theorem optW_5_21 : IsOptimalW (2 / 3 : ℚ) 5 21 (20494807232 / 31381059609 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 21
  rw [hDP_W5_21_25p1 (21, 819792289280) (by simp [valsW5_21_25p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,23) = 952544607872/1412147682405 ≈ 0.674536112. -/
theorem optW_5_23 : IsOptimalW (2 / 3 : ℚ) 5 23 (952544607872 / 1412147682405 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 23
  rw [hDP_W5_21_25p1 (23, 7620356862976) (by simp [valsW5_21_25p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,25) = 1765593325312/2541865828329 ≈ 0.694605241. -/
theorem optW_5_25 : IsOptimalW (2 / 3 : ℚ) 5 25 (1765593325312 / 2541865828329 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 25
  rw [hDP_W5_21_25p1 (25, 70623733012480) (by simp [valsW5_21_25p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.CTab
