import NoisyTournaments.Fast

/-! Verified table: objective R, K = 7, N = 0..10 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR7_0_10 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 1024), (6, 4096), (7, 16384), (8, 65536), (9, 262144), (10, 1048576)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R7_0_10 : ∀ nv ∈ valsR7_0_10,
    hDP (α := Equiv.Perm (Fin 7)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 7) (base := 0) _ (by norm_num) (canonFn_spec 7) hDP_relabel_R (leafRFast_spec 7)
    (T := buildTablesPar 7 0 (leafRFast (aboveTable 7)) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) (by native_decide)

/-- R(7,0) = 1/5040 ≈ 0.000198. -/
theorem optR_7_0 : IsOptimalR (2 / 3 : ℚ) 7 0 (1 / 5040 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 0
  rw [hDP_R7_0_10 (0, 1) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,1) = 1/3780 ≈ 0.000265. -/
theorem optR_7_1 : IsOptimalR (2 / 3 : ℚ) 7 1 (1 / 3780 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 1
  rw [hDP_R7_0_10 (1, 4) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,2) = 1/2835 ≈ 0.000353. -/
theorem optR_7_2 : IsOptimalR (2 / 3 : ℚ) 7 2 (1 / 2835 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 2
  rw [hDP_R7_0_10 (2, 16) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,3) = 4/8505 ≈ 0.000470. -/
theorem optR_7_3 : IsOptimalR (2 / 3 : ℚ) 7 3 (4 / 8505 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 3
  rw [hDP_R7_0_10 (3, 64) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,4) = 16/25515 ≈ 0.000627. -/
theorem optR_7_4 : IsOptimalR (2 / 3 : ℚ) 7 4 (16 / 25515 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 4
  rw [hDP_R7_0_10 (4, 256) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,5) = 64/76545 ≈ 0.000836. -/
theorem optR_7_5 : IsOptimalR (2 / 3 : ℚ) 7 5 (64 / 76545 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 5
  rw [hDP_R7_0_10 (5, 1024) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,6) = 256/229635 ≈ 0.001115. -/
theorem optR_7_6 : IsOptimalR (2 / 3 : ℚ) 7 6 (256 / 229635 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 6
  rw [hDP_R7_0_10 (6, 4096) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,7) = 1024/688905 ≈ 0.001486. -/
theorem optR_7_7 : IsOptimalR (2 / 3 : ℚ) 7 7 (1024 / 688905 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 7
  rw [hDP_R7_0_10 (7, 16384) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,8) = 4096/2066715 ≈ 0.001982. -/
theorem optR_7_8 : IsOptimalR (2 / 3 : ℚ) 7 8 (4096 / 2066715 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 8
  rw [hDP_R7_0_10 (8, 65536) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,9) = 16384/6200145 ≈ 0.002643. -/
theorem optR_7_9 : IsOptimalR (2 / 3 : ℚ) 7 9 (16384 / 6200145 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 9
  rw [hDP_R7_0_10 (9, 262144) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,10) = 65536/18600435 ≈ 0.003523. -/
theorem optR_7_10 : IsOptimalR (2 / 3 : ℚ) 7 10 (65536 / 18600435 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 10
  rw [hDP_R7_0_10 (10, 1048576) (by simp [valsR7_0_10])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
