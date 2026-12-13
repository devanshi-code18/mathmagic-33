import NoisyTournaments.Fast

/-! Verified table: objective W, K = 5, N = 1..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_1_12 : List (ℕ × ℕ) := [(1, 96), (2, 336), (3, 1152), (4, 3744), (5, 11968), (6, 37760), (7, 118320), (8, 370200), (9, 1150528), (10, 3577888), (11, 11068480), (12, 34208336)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W5_1_12 : ∀ nv ∈ valsW5_1_12,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 1) _ (by norm_num) (canonFn_spec 5) hDP_relabel_W (phiFast_spec 5 (by norm_num))
    (T := buildTablesPar 5 1 (phiFast 5 (groupsW 5)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by native_decide)

/-- W(5,1) = 4/15 ≈ 0.266667. -/
theorem optW_5_1 : IsOptimalW (2 / 3 : ℚ) 5 1 (4 / 15 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 1
  rw [hDP_W5_1_12 (1, 96) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,2) = 14/45 ≈ 0.311111. -/
theorem optW_5_2 : IsOptimalW (2 / 3 : ℚ) 5 2 (14 / 45 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 2
  rw [hDP_W5_1_12 (2, 336) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,3) = 16/45 ≈ 0.355556. -/
theorem optW_5_3 : IsOptimalW (2 / 3 : ℚ) 5 3 (16 / 45 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 3
  rw [hDP_W5_1_12 (3, 1152) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,4) = 52/135 ≈ 0.385185. -/
theorem optW_5_4 : IsOptimalW (2 / 3 : ℚ) 5 4 (52 / 135 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 4
  rw [hDP_W5_1_12 (4, 3744) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,5) = 1496/3645 ≈ 0.410425. -/
theorem optW_5_5 : IsOptimalW (2 / 3 : ℚ) 5 5 (1496 / 3645 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 5
  rw [hDP_W5_1_12 (5, 11968) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,6) = 944/2187 ≈ 0.431642. -/
theorem optW_5_6 : IsOptimalW (2 / 3 : ℚ) 5 6 (944 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 6
  rw [hDP_W5_1_12 (6, 37760) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,7) = 986/2187 ≈ 0.450846. -/
theorem optW_5_7 : IsOptimalW (2 / 3 : ℚ) 5 7 (986 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 7
  rw [hDP_W5_1_12 (7, 118320) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,8) = 3085/6561 ≈ 0.470203. -/
theorem optW_5_8 : IsOptimalW (2 / 3 : ℚ) 5 8 (3085 / 6561 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 8
  rw [hDP_W5_1_12 (8, 370200) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,9) = 143816/295245 ≈ 0.487107. -/
theorem optW_5_9 : IsOptimalW (2 / 3 : ℚ) 5 9 (143816 / 295245 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 9
  rw [hDP_W5_1_12 (9, 1150528) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,10) = 447236/885735 ≈ 0.504932. -/
theorem optW_5_10 : IsOptimalW (2 / 3 : ℚ) 5 10 (447236 / 885735 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 10
  rw [hDP_W5_1_12 (10, 3577888) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,11) = 276712/531441 ≈ 0.520682. -/
theorem optW_5_11 : IsOptimalW (2 / 3 : ℚ) 5 11 (276712 / 531441 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 11
  rw [hDP_W5_1_12 (11, 11068480) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,12) = 4276042/7971615 ≈ 0.536408. -/
theorem optW_5_12 : IsOptimalW (2 / 3 : ℚ) 5 12 (4276042 / 7971615 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 12
  rw [hDP_W5_1_12 (12, 34208336) (by simp [valsW5_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
