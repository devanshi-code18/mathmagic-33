import NoisyTournaments.Fast

/-! Verified table: objective W, K = 4, N = 1..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW4_1_12 : List (ℕ × ℕ) := [(1, 24), (2, 84), (3, 288), (4, 912), (5, 2880), (6, 8992), (7, 28224), (8, 87488), (9, 271872), (10, 839872), (11, 2592000), (12, 7980672)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W4_1_12 : ∀ nv ∈ valsW4_1_12,
    hDP (α := Fin 4) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 1) _ (by norm_num) (canonFn_spec 4) hDP_relabel_W (phiFast_spec 4 (by norm_num))
    (T := buildTablesPar 4 1 (phiFast 4 (groupsW 4)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by native_decide)

/-- W(4,1) = 1/3 ≈ 0.333333. -/
theorem optW_4_1 : IsOptimalW (2 / 3 : ℚ) 4 1 (1 / 3 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 1
  rw [hDP_W4_1_12 (1, 24) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,2) = 7/18 ≈ 0.388889. -/
theorem optW_4_2 : IsOptimalW (2 / 3 : ℚ) 4 2 (7 / 18 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 2
  rw [hDP_W4_1_12 (2, 84) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,3) = 4/9 ≈ 0.444444. -/
theorem optW_4_3 : IsOptimalW (2 / 3 : ℚ) 4 3 (4 / 9 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 3
  rw [hDP_W4_1_12 (3, 288) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,4) = 38/81 ≈ 0.469136. -/
theorem optW_4_4 : IsOptimalW (2 / 3 : ℚ) 4 4 (38 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 4
  rw [hDP_W4_1_12 (4, 912) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,5) = 40/81 ≈ 0.493827. -/
theorem optW_4_5 : IsOptimalW (2 / 3 : ℚ) 4 5 (40 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 5
  rw [hDP_W4_1_12 (5, 2880) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,6) = 1124/2187 ≈ 0.513946. -/
theorem optW_4_6 : IsOptimalW (2 / 3 : ℚ) 4 6 (1124 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 6
  rw [hDP_W4_1_12 (6, 8992) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,7) = 392/729 ≈ 0.537723. -/
theorem optW_4_7 : IsOptimalW (2 / 3 : ℚ) 4 7 (392 / 729 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 7
  rw [hDP_W4_1_12 (7, 28224) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,8) = 10936/19683 ≈ 0.555606. -/
theorem optW_4_8 : IsOptimalW (2 / 3 : ℚ) 4 8 (10936 / 19683 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 8
  rw [hDP_W4_1_12 (8, 87488) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,9) = 3776/6561 ≈ 0.575522. -/
theorem optW_4_9 : IsOptimalW (2 / 3 : ℚ) 4 9 (3776 / 6561 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 9
  rw [hDP_W4_1_12 (9, 271872) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,10) = 104984/177147 ≈ 0.592638. -/
theorem optW_4_10 : IsOptimalW (2 / 3 : ℚ) 4 10 (104984 / 177147 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 10
  rw [hDP_W4_1_12 (10, 839872) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,11) = 4000/6561 ≈ 0.609663. -/
theorem optW_4_11 : IsOptimalW (2 / 3 : ℚ) 4 11 (4000 / 6561 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 11
  rw [hDP_W4_1_12 (11, 2592000) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,12) = 332528/531441 ≈ 0.625710. -/
theorem optW_4_12 : IsOptimalW (2 / 3 : ℚ) 4 12 (332528 / 531441 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 12
  rw [hDP_W4_1_12 (12, 7980672) (by simp [valsW4_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
