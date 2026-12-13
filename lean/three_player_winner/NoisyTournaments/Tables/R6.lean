import NoisyTournaments.Fast

/-! Verified table: objective R, K = 6, N = 0..7 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR6_0_7 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 1024), (6, 4096), (7, 16384)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R6_0_7 : ∀ nv ∈ valsR6_0_7,
    hDP (α := Equiv.Perm (Fin 6)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 0) _ (by norm_num) (canonFn_spec 6) hDP_relabel_R (leafRFast_spec 6)
    (T := buildTablesPar 6 0 (leafRFast (aboveTable 6)) [0, 1, 2, 3, 4, 5, 6, 7]) (by native_decide)

/-- R(6,0) = 1/720 ≈ 0.001389. -/
theorem optR_6_0 : IsOptimalR (2 / 3 : ℚ) 6 0 (1 / 720 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 0
  rw [hDP_R6_0_7 (0, 1) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,1) = 1/540 ≈ 0.001852. -/
theorem optR_6_1 : IsOptimalR (2 / 3 : ℚ) 6 1 (1 / 540 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 1
  rw [hDP_R6_0_7 (1, 4) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,2) = 1/405 ≈ 0.002469. -/
theorem optR_6_2 : IsOptimalR (2 / 3 : ℚ) 6 2 (1 / 405 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 2
  rw [hDP_R6_0_7 (2, 16) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,3) = 4/1215 ≈ 0.003292. -/
theorem optR_6_3 : IsOptimalR (2 / 3 : ℚ) 6 3 (4 / 1215 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 3
  rw [hDP_R6_0_7 (3, 64) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,4) = 16/3645 ≈ 0.004390. -/
theorem optR_6_4 : IsOptimalR (2 / 3 : ℚ) 6 4 (16 / 3645 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 4
  rw [hDP_R6_0_7 (4, 256) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,5) = 64/10935 ≈ 0.005853. -/
theorem optR_6_5 : IsOptimalR (2 / 3 : ℚ) 6 5 (64 / 10935 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 5
  rw [hDP_R6_0_7 (5, 1024) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,6) = 256/32805 ≈ 0.007804. -/
theorem optR_6_6 : IsOptimalR (2 / 3 : ℚ) 6 6 (256 / 32805 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 6
  rw [hDP_R6_0_7 (6, 4096) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,7) = 1024/98415 ≈ 0.010405. -/
theorem optR_6_7 : IsOptimalR (2 / 3 : ℚ) 6 7 (1024 / 98415 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 7
  rw [hDP_R6_0_7 (7, 16384) (by simp [valsR6_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
