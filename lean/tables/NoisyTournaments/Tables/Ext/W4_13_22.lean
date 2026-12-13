import NoisyTournaments.Fast

/-! Verified table: objective W, K = 4, N = 13..22 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW4_13_22 : List (ℕ × ℕ) := [(13, 24531584), (14, 75247872), (15, 230622976), (16, 705094144), (17, 2156239360), (18, 6574484992), (19, 20065859072), (20, 61053227520), (21, 186006091776), (22, 565010808832)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W4_13_22 : ∀ nv ∈ valsW4_13_22,
    hDP (α := Fin 4) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 1) _ (by norm_num) (canonFn_spec 4) hDP_relabel_W (phiFast_spec 4 (by norm_num))
    (T := buildTablesPar 4 1 (phiFast 4 (groupsW 4)) [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (by native_decide)

/-- W(4,13) = 3066448/4782969 ≈ 0.641118. -/
theorem optW_4_13 : IsOptimalW (2 / 3 : ℚ) 4 13 (3066448 / 4782969 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 13
  rw [hDP_W4_13_22 (13, 24531584) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,14) = 3135328/4782969 ≈ 0.655519. -/
theorem optW_4_14 : IsOptimalW (2 / 3 : ℚ) 4 14 (3135328 / 4782969 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 14
  rw [hDP_W4_13_22 (14, 75247872) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,15) = 28827872/43046721 ≈ 0.669688. -/
theorem optW_4_15 : IsOptimalW (2 / 3 : ℚ) 4 15 (28827872 / 43046721 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 15
  rw [hDP_W4_13_22 (15, 230622976) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,16) = 88136768/129140163 ≈ 0.682489. -/
theorem optW_4_16 : IsOptimalW (2 / 3 : ℚ) 4 16 (88136768 / 129140163 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 16
  rw [hDP_W4_13_22 (16, 705094144) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,17) = 269529920/387420489 ≈ 0.695704. -/
theorem optW_4_17 : IsOptimalW (2 / 3 : ℚ) 4 17 (269529920 / 387420489 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 17
  rw [hDP_W4_13_22 (17, 2156239360) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,18) = 821810624/1162261467 ≈ 0.707079. -/
theorem optW_4_18 : IsOptimalW (2 / 3 : ℚ) 4 18 (821810624 / 1162261467 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 18
  rw [hDP_W4_13_22 (18, 6574484992) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,19) = 2508232384/3486784401 ≈ 0.719354. -/
theorem optW_4_19 : IsOptimalW (2 / 3 : ℚ) 4 19 (2508232384 / 3486784401 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 19
  rw [hDP_W4_13_22 (19, 20065859072) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,20) = 2543884480/3486784401 ≈ 0.729579. -/
theorem optW_4_20 : IsOptimalW (2 / 3 : ℚ) 4 20 (2543884480 / 3486784401 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 20
  rw [hDP_W4_13_22 (20, 61053227520) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,21) = 7750253824/10460353203 ≈ 0.740917. -/
theorem optW_4_21 : IsOptimalW (2 / 3 : ℚ) 4 21 (7750253824 / 10460353203 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 21
  rw [hDP_W4_13_22 (21, 186006091776) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,22) = 70626351104/94143178827 ≈ 0.750201. -/
theorem optW_4_22 : IsOptimalW (2 / 3 : ℚ) 4 22 (70626351104 / 94143178827 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 22
  rw [hDP_W4_13_22 (22, 565010808832) (by simp [valsW4_13_22])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
