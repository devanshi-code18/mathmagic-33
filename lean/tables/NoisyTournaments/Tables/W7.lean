import NoisyTournaments.Fast

/-! Verified table: objective W, K = 7, N = 1..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW7_1_12 : List (ℕ × ℕ) := [(1, 2880), (2, 10080), (3, 34560), (4, 112320), (5, 362880), (6, 1166400), (7, 3706560), (8, 11703504), (9, 36806400), (10, 114887680), (11, 357631360), (12, 1109954480)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W7_1_12 : ∀ nv ∈ valsW7_1_12,
    hDP (α := Fin 7) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 7) (base := 1) _ (by norm_num) (canonFn_spec 7) hDP_relabel_W (phiFast_spec 7 (by norm_num))
    (T := buildTablesPar 7 1 (phiFast 7 (groupsW 7)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by native_decide)

/-- W(7,1) = 4/21 ≈ 0.190476. -/
theorem optW_7_1 : IsOptimalW (2 / 3 : ℚ) 7 1 (4 / 21 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 1
  rw [hDP_W7_1_12 (1, 2880) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,2) = 2/9 ≈ 0.222222. -/
theorem optW_7_2 : IsOptimalW (2 / 3 : ℚ) 7 2 (2 / 9 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 2
  rw [hDP_W7_1_12 (2, 10080) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,3) = 16/63 ≈ 0.253968. -/
theorem optW_7_3 : IsOptimalW (2 / 3 : ℚ) 7 3 (16 / 63 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 3
  rw [hDP_W7_1_12 (3, 34560) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,4) = 52/189 ≈ 0.275132. -/
theorem optW_7_4 : IsOptimalW (2 / 3 : ℚ) 7 4 (52 / 189 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 4
  rw [hDP_W7_1_12 (4, 112320) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,5) = 8/27 ≈ 0.296296. -/
theorem optW_7_5 : IsOptimalW (2 / 3 : ℚ) 7 5 (8 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 5
  rw [hDP_W7_1_12 (5, 362880) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,6) = 20/63 ≈ 0.317460. -/
theorem optW_7_6 : IsOptimalW (2 / 3 : ℚ) 7 6 (20 / 63 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 6
  rw [hDP_W7_1_12 (6, 1166400) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,7) = 572/1701 ≈ 0.336273. -/
theorem optW_7_7 : IsOptimalW (2 / 3 : ℚ) 7 7 (572 / 1701 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 7
  rw [hDP_W7_1_12 (7, 3706560) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,8) = 243823/688905 ≈ 0.353928. -/
theorem optW_7_8 : IsOptimalW (2 / 3 : ℚ) 7 8 (243823 / 688905 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 8
  rw [hDP_W7_1_12 (8, 11703504) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,9) = 5680/15309 ≈ 0.371024. -/
theorem optW_7_9 : IsOptimalW (2 / 3 : ℚ) 7 9 (5680 / 15309 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 9
  rw [hDP_W7_1_12 (9, 36806400) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,10) = 1436096/3720087 ≈ 0.386038. -/
theorem optW_7_10 : IsOptimalW (2 / 3 : ℚ) 7 10 (1436096 / 3720087 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 10
  rw [hDP_W7_1_12 (10, 114887680) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,11) = 4470392/11160261 ≈ 0.400563. -/
theorem optW_7_11 : IsOptimalW (2 / 3 : ℚ) 7 11 (4470392 / 11160261 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 11
  rw [hDP_W7_1_12 (11, 357631360) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(7,12) = 13874431/33480783 ≈ 0.414400. -/
theorem optW_7_12 : IsOptimalW (2 / 3 : ℚ) 7 12 (13874431 / 33480783 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 12
  rw [hDP_W7_1_12 (12, 1109954480) (by simp [valsW7_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
