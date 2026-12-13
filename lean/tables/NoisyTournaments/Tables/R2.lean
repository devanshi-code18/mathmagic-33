import NoisyTournaments.Fast

/-! Verified table: objective R, K = 2, N = 0..7 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR2_0_7 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 12), (3, 40), (4, 120), (5, 384), (6, 1152), (7, 3616)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R2_0_7 : ∀ nv ∈ valsR2_0_7,
    hDP (α := Equiv.Perm (Fin 2)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 0) _ (by norm_num) (canonFn_spec 2) hDP_relabel_R (leafRFast_spec 2)
    (T := buildTablesPar 2 0 (leafRFast (aboveTable 2)) [0, 1, 2, 3, 4, 5, 6, 7]) (by native_decide)

/-- R(2,0) = 1/2 ≈ 0.500000. -/
theorem optR_2_0 : IsOptimalR (2 / 3 : ℚ) 2 0 (1 / 2 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 0
  rw [hDP_R2_0_7 (0, 1) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,1) = 2/3 ≈ 0.666667. -/
theorem optR_2_1 : IsOptimalR (2 / 3 : ℚ) 2 1 (2 / 3 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 1
  rw [hDP_R2_0_7 (1, 4) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,2) = 2/3 ≈ 0.666667. -/
theorem optR_2_2 : IsOptimalR (2 / 3 : ℚ) 2 2 (2 / 3 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 2
  rw [hDP_R2_0_7 (2, 12) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,3) = 20/27 ≈ 0.740741. -/
theorem optR_2_3 : IsOptimalR (2 / 3 : ℚ) 2 3 (20 / 27 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 3
  rw [hDP_R2_0_7 (3, 40) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,4) = 20/27 ≈ 0.740741. -/
theorem optR_2_4 : IsOptimalR (2 / 3 : ℚ) 2 4 (20 / 27 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 4
  rw [hDP_R2_0_7 (4, 120) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,5) = 64/81 ≈ 0.790123. -/
theorem optR_2_5 : IsOptimalR (2 / 3 : ℚ) 2 5 (64 / 81 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 5
  rw [hDP_R2_0_7 (5, 384) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,6) = 64/81 ≈ 0.790123. -/
theorem optR_2_6 : IsOptimalR (2 / 3 : ℚ) 2 6 (64 / 81 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 6
  rw [hDP_R2_0_7 (6, 1152) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,7) = 1808/2187 ≈ 0.826703. -/
theorem optR_2_7 : IsOptimalR (2 / 3 : ℚ) 2 7 (1808 / 2187 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 7
  rw [hDP_R2_0_7 (7, 3616) (by simp [valsR2_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
