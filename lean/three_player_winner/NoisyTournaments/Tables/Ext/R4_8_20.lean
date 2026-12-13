import NoisyTournaments.Fast

/-! Verified table: objective R, K = 4, N = 8..20 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR4_8_20 : List (ℕ × ℕ) := [(8, 31744), (9, 102400), (10, 330752), (11, 1075200), (12, 3395584), (13, 10895360), (14, 34377728), (15, 108584960), (16, 342147072), (17, 1071644672), (18, 3360047104), (19, 10480615424), (20, 32684048384)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R4_8_20 : ∀ nv ∈ valsR4_8_20,
    hDP (α := Equiv.Perm (Fin 4)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 0) _ (by norm_num) (canonFn_spec 4) hDP_relabel_R (leafRFast_spec 4)
    (T := buildTablesPar 4 0 (leafRFast (aboveTable 4)) [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (by native_decide)

/-- R(4,8) = 3968/19683 ≈ 0.201595. -/
theorem optR_4_8 : IsOptimalR (2 / 3 : ℚ) 4 8 (3968 / 19683 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 8
  rw [hDP_R4_8_20 (8, 31744) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,9) = 12800/59049 ≈ 0.216769. -/
theorem optR_4_9 : IsOptimalR (2 / 3 : ℚ) 4 9 (12800 / 59049 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 9
  rw [hDP_R4_8_20 (9, 102400) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,10) = 41344/177147 ≈ 0.233388. -/
theorem optR_4_10 : IsOptimalR (2 / 3 : ℚ) 4 10 (41344 / 177147 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 10
  rw [hDP_R4_8_20 (10, 330752) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,11) = 44800/177147 ≈ 0.252897. -/
theorem optR_4_11 : IsOptimalR (2 / 3 : ℚ) 4 11 (44800 / 177147 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 11
  rw [hDP_R4_8_20 (11, 1075200) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,12) = 424448/1594323 ≈ 0.266225. -/
theorem optR_4_12 : IsOptimalR (2 / 3 : ℚ) 4 12 (424448 / 1594323 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 12
  rw [hDP_R4_8_20 (12, 3395584) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,13) = 1361920/4782969 ≈ 0.284744. -/
theorem optR_4_13 : IsOptimalR (2 / 3 : ℚ) 4 13 (1361920 / 4782969 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 13
  rw [hDP_R4_8_20 (13, 10895360) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,14) = 4297216/14348907 ≈ 0.299480. -/
theorem optR_4_14 : IsOptimalR (2 / 3 : ℚ) 4 14 (4297216 / 14348907 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 14
  rw [hDP_R4_8_20 (14, 34377728) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,15) = 13573120/43046721 ≈ 0.315311. -/
theorem optR_4_15 : IsOptimalR (2 / 3 : ℚ) 4 15 (13573120 / 43046721 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 15
  rw [hDP_R4_8_20 (15, 108584960) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,16) = 14256128/43046721 ≈ 0.331178. -/
theorem optR_4_16 : IsOptimalR (2 / 3 : ℚ) 4 16 (14256128 / 43046721 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 16
  rw [hDP_R4_8_20 (16, 342147072) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,17) = 133955584/387420489 ≈ 0.345763. -/
theorem optR_4_17 : IsOptimalR (2 / 3 : ℚ) 4 17 (133955584 / 387420489 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 17
  rw [hDP_R4_8_20 (17, 1071644672) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,18) = 420005888/1162261467 ≈ 0.361370. -/
theorem optR_4_18 : IsOptimalR (2 / 3 : ℚ) 4 18 (420005888 / 1162261467 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 18
  rw [hDP_R4_8_20 (18, 3360047104) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,19) = 1310076928/3486784401 ≈ 0.375726. -/
theorem optR_4_19 : IsOptimalR (2 / 3 : ℚ) 4 19 (1310076928 / 3486784401 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 19
  rw [hDP_R4_8_20 (19, 10480615424) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,20) = 4085506048/10460353203 ≈ 0.390571. -/
theorem optR_4_20 : IsOptimalR (2 / 3 : ℚ) 4 20 (4085506048 / 10460353203 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 20
  rw [hDP_R4_8_20 (20, 32684048384) (by simp [valsR4_8_20])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
