import NoisyTournaments.Fast

/-! Verified table: objective R, K = 4, N = 0..7 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR4_0_7 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 896), (6, 2816), (7, 9728)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R4_0_7 : ∀ nv ∈ valsR4_0_7,
    hDP (α := Equiv.Perm (Fin 4)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 0) _ (by norm_num) (canonFn_spec 4) hDP_relabel_R (leafRFast_spec 4)
    (T := buildTablesPar 4 0 (leafRFast (aboveTable 4)) [0, 1, 2, 3, 4, 5, 6, 7]) (by native_decide)

/-- R(4,0) = 1/24 ≈ 0.041667. -/
theorem optR_4_0 : IsOptimalR (2 / 3 : ℚ) 4 0 (1 / 24 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 0
  rw [hDP_R4_0_7 (0, 1) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,1) = 1/18 ≈ 0.055556. -/
theorem optR_4_1 : IsOptimalR (2 / 3 : ℚ) 4 1 (1 / 18 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 1
  rw [hDP_R4_0_7 (1, 4) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,2) = 2/27 ≈ 0.074074. -/
theorem optR_4_2 : IsOptimalR (2 / 3 : ℚ) 4 2 (2 / 27 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 2
  rw [hDP_R4_0_7 (2, 16) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,3) = 8/81 ≈ 0.098765. -/
theorem optR_4_3 : IsOptimalR (2 / 3 : ℚ) 4 3 (8 / 81 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 3
  rw [hDP_R4_0_7 (3, 64) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,4) = 32/243 ≈ 0.131687. -/
theorem optR_4_4 : IsOptimalR (2 / 3 : ℚ) 4 4 (32 / 243 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 4
  rw [hDP_R4_0_7 (4, 256) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,5) = 112/729 ≈ 0.153635. -/
theorem optR_4_5 : IsOptimalR (2 / 3 : ℚ) 4 5 (112 / 729 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 5
  rw [hDP_R4_0_7 (5, 896) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,6) = 352/2187 ≈ 0.160951. -/
theorem optR_4_6 : IsOptimalR (2 / 3 : ℚ) 4 6 (352 / 2187 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 6
  rw [hDP_R4_0_7 (6, 2816) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,7) = 1216/6561 ≈ 0.185338. -/
theorem optR_4_7 : IsOptimalR (2 / 3 : ℚ) 4 7 (1216 / 6561 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 7
  rw [hDP_R4_0_7 (7, 9728) (by simp [valsR4_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
