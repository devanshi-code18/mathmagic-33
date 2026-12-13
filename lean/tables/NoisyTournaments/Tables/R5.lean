import NoisyTournaments.Fast

/-! Verified table: objective R, K = 5, N = 0..7 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR5_0_7 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 1024), (6, 4096), (7, 15872)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R5_0_7 : ∀ nv ∈ valsR5_0_7,
    hDP (α := Equiv.Perm (Fin 5)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 0) _ (by norm_num) (canonFn_spec 5) hDP_relabel_R (leafRFast_spec 5)
    (T := buildTablesPar 5 0 (leafRFast (aboveTable 5)) [0, 1, 2, 3, 4, 5, 6, 7]) (by native_decide)

/-- R(5,0) = 1/120 ≈ 0.008333. -/
theorem optR_5_0 : IsOptimalR (2 / 3 : ℚ) 5 0 (1 / 120 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 0
  rw [hDP_R5_0_7 (0, 1) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,1) = 1/90 ≈ 0.011111. -/
theorem optR_5_1 : IsOptimalR (2 / 3 : ℚ) 5 1 (1 / 90 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 1
  rw [hDP_R5_0_7 (1, 4) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,2) = 2/135 ≈ 0.014815. -/
theorem optR_5_2 : IsOptimalR (2 / 3 : ℚ) 5 2 (2 / 135 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 2
  rw [hDP_R5_0_7 (2, 16) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,3) = 8/405 ≈ 0.019753. -/
theorem optR_5_3 : IsOptimalR (2 / 3 : ℚ) 5 3 (8 / 405 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 3
  rw [hDP_R5_0_7 (3, 64) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,4) = 32/1215 ≈ 0.026337. -/
theorem optR_5_4 : IsOptimalR (2 / 3 : ℚ) 5 4 (32 / 1215 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 4
  rw [hDP_R5_0_7 (4, 256) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,5) = 128/3645 ≈ 0.035117. -/
theorem optR_5_5 : IsOptimalR (2 / 3 : ℚ) 5 5 (128 / 3645 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 5
  rw [hDP_R5_0_7 (5, 1024) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,6) = 512/10935 ≈ 0.046822. -/
theorem optR_5_6 : IsOptimalR (2 / 3 : ℚ) 5 6 (512 / 10935 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 6
  rw [hDP_R5_0_7 (6, 4096) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,7) = 1984/32805 ≈ 0.060479. -/
theorem optR_5_7 : IsOptimalR (2 / 3 : ℚ) 5 7 (1984 / 32805 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 7
  rw [hDP_R5_0_7 (7, 15872) (by simp [valsR5_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
