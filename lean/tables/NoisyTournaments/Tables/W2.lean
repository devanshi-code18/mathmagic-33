import NoisyTournaments.Fast

/-! Verified table: objective W, K = 2, N = 1..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW2_1_12 : List (ℕ × ℕ) := [(1, 4), (2, 12), (3, 40), (4, 120), (5, 384), (6, 1152), (7, 3616), (8, 10848), (9, 33664), (10, 100992), (11, 311040), (12, 933120)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W2_1_12 : ∀ nv ∈ valsW2_1_12,
    hDP (α := Fin 2) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 1) _ (by norm_num) (canonFn_spec 2) hDP_relabel_W (phiFast_spec 2 (by norm_num))
    (T := buildTablesPar 2 1 (phiFast 2 (groupsW 2)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by native_decide)

/-- W(2,1) = 2/3 ≈ 0.666667. -/
theorem optW_2_1 : IsOptimalW (2 / 3 : ℚ) 2 1 (2 / 3 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 1
  rw [hDP_W2_1_12 (1, 4) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,2) = 2/3 ≈ 0.666667. -/
theorem optW_2_2 : IsOptimalW (2 / 3 : ℚ) 2 2 (2 / 3 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 2
  rw [hDP_W2_1_12 (2, 12) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,3) = 20/27 ≈ 0.740741. -/
theorem optW_2_3 : IsOptimalW (2 / 3 : ℚ) 2 3 (20 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 3
  rw [hDP_W2_1_12 (3, 40) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,4) = 20/27 ≈ 0.740741. -/
theorem optW_2_4 : IsOptimalW (2 / 3 : ℚ) 2 4 (20 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 4
  rw [hDP_W2_1_12 (4, 120) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,5) = 64/81 ≈ 0.790123. -/
theorem optW_2_5 : IsOptimalW (2 / 3 : ℚ) 2 5 (64 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 5
  rw [hDP_W2_1_12 (5, 384) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,6) = 64/81 ≈ 0.790123. -/
theorem optW_2_6 : IsOptimalW (2 / 3 : ℚ) 2 6 (64 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 6
  rw [hDP_W2_1_12 (6, 1152) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,7) = 1808/2187 ≈ 0.826703. -/
theorem optW_2_7 : IsOptimalW (2 / 3 : ℚ) 2 7 (1808 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 7
  rw [hDP_W2_1_12 (7, 3616) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,8) = 1808/2187 ≈ 0.826703. -/
theorem optW_2_8 : IsOptimalW (2 / 3 : ℚ) 2 8 (1808 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 8
  rw [hDP_W2_1_12 (8, 10848) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,9) = 16832/19683 ≈ 0.855154. -/
theorem optW_2_9 : IsOptimalW (2 / 3 : ℚ) 2 9 (16832 / 19683 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 9
  rw [hDP_W2_1_12 (9, 33664) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,10) = 16832/19683 ≈ 0.855154. -/
theorem optW_2_10 : IsOptimalW (2 / 3 : ℚ) 2 10 (16832 / 19683 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 10
  rw [hDP_W2_1_12 (10, 100992) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,11) = 640/729 ≈ 0.877915. -/
theorem optW_2_11 : IsOptimalW (2 / 3 : ℚ) 2 11 (640 / 729 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 11
  rw [hDP_W2_1_12 (11, 311040) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,12) = 640/729 ≈ 0.877915. -/
theorem optW_2_12 : IsOptimalW (2 / 3 : ℚ) 2 12 (640 / 729 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 12
  rw [hDP_W2_1_12 (12, 933120) (by simp [valsW2_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
