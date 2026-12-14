import NoisyTournaments.P4.CChecker

/-! Verified table (compact checker): objective W, K = 5, N ∈ [20, 22, 24] (p = 2/3, native evaluation). -/

namespace NoisyTournament.P4.CTab

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_20_24p0 : List (ℕ × ℕ) := [(20, 268564308480), (22, 2500186719232), (24, 23205739853312)]

/-- Key levels of the forward pass (untrusted), roots [24]. -/
def levelsW5_20_24p0 : List KeyLevel := buildKeyLevels 5 6 1 32 32768 (fun _ => 20) (canonKeySig 5 6 720) [24]

/-- Native evaluation of the compact checker. -/
theorem checkW5_20_24p0 :
    verifyRootsC 5 6 1 (phiFast 5 (groupsW 5)) (canonSig 5 6 720) 512 levelsW5_20_24p0 valsW5_20_24p0 = true := by
  native_decide

/-- Table check: every listed `hDP` value is exact. -/
theorem hDP_W5_20_24p0 : ∀ nv ∈ valsW5_20_24p0,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsC_sound (K := 5) WinnerCorrect (canonSig_spec 5 6 720) hDP_relabel_W (by norm_num) (by norm_num) (phiFast_spec 5 (by norm_num)) checkW5_20_24p0

/-- W(5,20) = 248670656/387420489 ≈ 0.641862429. -/
theorem optW_5_20 : IsOptimalW (2 / 3 : ℚ) 5 20 (248670656 / 387420489 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 20
  rw [hDP_W5_20_24p0 (20, 268564308480) (by simp [valsW5_20_24p0])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,22) = 312523339904/470715894135 ≈ 0.663931989. -/
theorem optW_5_22 : IsOptimalW (2 / 3 : ℚ) 5 22 (312523339904 / 470715894135 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 22
  rw [hDP_W5_20_24p0 (22, 2500186719232) (by simp [valsW5_20_24p0])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,24) = 2900717481664/4236443047215 ≈ 0.684705884. -/
theorem optW_5_24 : IsOptimalW (2 / 3 : ℚ) 5 24 (2900717481664 / 4236443047215 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 24
  rw [hDP_W5_20_24p0 (24, 23205739853312) (by simp [valsW5_20_24p0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.CTab
