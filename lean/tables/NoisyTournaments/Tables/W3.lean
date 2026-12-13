import NoisyTournaments.Fast

/-! Verified table: objective W, K = 3, N = 1..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW3_1_12 : List (ℕ × ℕ) := [(1, 8), (2, 28), (3, 88), (4, 280), (5, 888), (6, 2752), (7, 8608), (8, 26512), (9, 81984), (10, 251616), (11, 773088), (12, 2364224)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W3_1_12 : ∀ nv ∈ valsW3_1_12,
    hDP (α := Fin 3) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_W (phiFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiFast 3 (groupsW 3)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by native_decide)

/-- W(3,1) = 4/9 ≈ 0.444444. -/
theorem optW_3_1 : IsOptimalW (2 / 3 : ℚ) 3 1 (4 / 9 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 1
  rw [hDP_W3_1_12 (1, 8) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,2) = 14/27 ≈ 0.518519. -/
theorem optW_3_2 : IsOptimalW (2 / 3 : ℚ) 3 2 (14 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 2
  rw [hDP_W3_1_12 (2, 28) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,3) = 44/81 ≈ 0.543210. -/
theorem optW_3_3 : IsOptimalW (2 / 3 : ℚ) 3 3 (44 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 3
  rw [hDP_W3_1_12 (3, 88) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,4) = 140/243 ≈ 0.576132. -/
theorem optW_3_4 : IsOptimalW (2 / 3 : ℚ) 3 4 (140 / 243 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 4
  rw [hDP_W3_1_12 (4, 280) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,5) = 148/243 ≈ 0.609053. -/
theorem optW_3_5 : IsOptimalW (2 / 3 : ℚ) 3 5 (148 / 243 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 5
  rw [hDP_W3_1_12 (5, 888) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,6) = 1376/2187 ≈ 0.629172. -/
theorem optW_3_6 : IsOptimalW (2 / 3 : ℚ) 3 6 (1376 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 6
  rw [hDP_W3_1_12 (6, 2752) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,7) = 4304/6561 ≈ 0.655998. -/
theorem optW_3_7 : IsOptimalW (2 / 3 : ℚ) 3 7 (4304 / 6561 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 7
  rw [hDP_W3_1_12 (7, 8608) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,8) = 13256/19683 ≈ 0.673475. -/
theorem optW_3_8 : IsOptimalW (2 / 3 : ℚ) 3 8 (13256 / 19683 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 8
  rw [hDP_W3_1_12 (8, 26512) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,9) = 13664/19683 ≈ 0.694203. -/
theorem optW_3_9 : IsOptimalW (2 / 3 : ℚ) 3 9 (13664 / 19683 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 9
  rw [hDP_W3_1_12 (9, 81984) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,10) = 41936/59049 ≈ 0.710190. -/
theorem optW_3_10 : IsOptimalW (2 / 3 : ℚ) 3 10 (41936 / 59049 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 10
  rw [hDP_W3_1_12 (10, 251616) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,11) = 128848/177147 ≈ 0.727351. -/
theorem optW_3_11 : IsOptimalW (2 / 3 : ℚ) 3 11 (128848 / 177147 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 11
  rw [hDP_W3_1_12 (11, 773088) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,12) = 1182112/1594323 ≈ 0.741451. -/
theorem optW_3_12 : IsOptimalW (2 / 3 : ℚ) 3 12 (1182112 / 1594323 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 12
  rw [hDP_W3_1_12 (12, 2364224) (by simp [valsW3_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
