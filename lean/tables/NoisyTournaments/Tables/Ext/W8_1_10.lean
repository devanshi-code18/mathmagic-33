import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 8, N = 1..10 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW8_1_10 : List (ℕ × ℕ) := [(1, 20160), (2, 70560), (3, 241920), (4, 786240), (5, 2540160), (6, 8164800), (7, 26127360), (8, 82736640), (9, 261273600), (10, 815782656)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W8_1_10 : ∀ nv ∈ valsW8_1_10,
    hDP (α := Fin 8) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 8) (base := 1) _ (by norm_num) (canonFn_spec 8) hDP_relabel_W (phiFast_spec 8 (by norm_num))
    (T := buildTablesPar 8 1 (phiFast 8 (groupsW 8)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (by native_decide)

/-- W(8,1) = 1/6 ≈ 0.166667. -/
theorem optW_8_1 : IsOptimalW (2 / 3 : ℚ) 8 1 (1 / 6 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 1
  rw [hDP_W8_1_10 (1, 20160) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,2) = 7/36 ≈ 0.194444. -/
theorem optW_8_2 : IsOptimalW (2 / 3 : ℚ) 8 2 (7 / 36 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 2
  rw [hDP_W8_1_10 (2, 70560) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,3) = 2/9 ≈ 0.222222. -/
theorem optW_8_3 : IsOptimalW (2 / 3 : ℚ) 8 3 (2 / 9 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 3
  rw [hDP_W8_1_10 (3, 241920) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,4) = 13/54 ≈ 0.240741. -/
theorem optW_8_4 : IsOptimalW (2 / 3 : ℚ) 8 4 (13 / 54 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 4
  rw [hDP_W8_1_10 (4, 786240) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,5) = 7/27 ≈ 0.259259. -/
theorem optW_8_5 : IsOptimalW (2 / 3 : ℚ) 8 5 (7 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 5
  rw [hDP_W8_1_10 (5, 2540160) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,6) = 5/18 ≈ 0.277778. -/
theorem optW_8_6 : IsOptimalW (2 / 3 : ℚ) 8 6 (5 / 18 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 6
  rw [hDP_W8_1_10 (6, 8164800) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,7) = 8/27 ≈ 0.296296. -/
theorem optW_8_7 : IsOptimalW (2 / 3 : ℚ) 8 7 (8 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 7
  rw [hDP_W8_1_10 (7, 26127360) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,8) = 76/243 ≈ 0.312757. -/
theorem optW_8_8 : IsOptimalW (2 / 3 : ℚ) 8 8 (76 / 243 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 8
  rw [hDP_W8_1_10 (8, 82736640) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,9) = 80/243 ≈ 0.329218. -/
theorem optW_8_9 : IsOptimalW (2 / 3 : ℚ) 8 9 (80 / 243 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 9
  rw [hDP_W8_1_10 (9, 261273600) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(8,10) = 2124434/6200145 ≈ 0.342643. -/
theorem optW_8_10 : IsOptimalW (2 / 3 : ℚ) 8 10 (2124434 / 6200145 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 10
  rw [hDP_W8_1_10 (10, 815782656) (by simp [valsW8_1_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
