import NoisyTournaments.Fast

/-! Verified table: objective R, K = 3, N = 0..7 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR3_0_7 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 56), (4, 176), (5, 592), (6, 1888), (7, 5984)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R3_0_7 : ∀ nv ∈ valsR3_0_7,
    hDP (α := Equiv.Perm (Fin 3)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 0) _ (by norm_num) (canonFn_spec 3) hDP_relabel_R (leafRFast_spec 3)
    (T := buildTablesPar 3 0 (leafRFast (aboveTable 3)) [0, 1, 2, 3, 4, 5, 6, 7]) (by native_decide)

/-- R(3,0) = 1/6 ≈ 0.166667. -/
theorem optR_3_0 : IsOptimalR (2 / 3 : ℚ) 3 0 (1 / 6 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 0
  rw [hDP_R3_0_7 (0, 1) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,1) = 2/9 ≈ 0.222222. -/
theorem optR_3_1 : IsOptimalR (2 / 3 : ℚ) 3 1 (2 / 9 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 1
  rw [hDP_R3_0_7 (1, 4) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,2) = 8/27 ≈ 0.296296. -/
theorem optR_3_2 : IsOptimalR (2 / 3 : ℚ) 3 2 (8 / 27 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 2
  rw [hDP_R3_0_7 (2, 16) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,3) = 28/81 ≈ 0.345679. -/
theorem optR_3_3 : IsOptimalR (2 / 3 : ℚ) 3 3 (28 / 81 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 3
  rw [hDP_R3_0_7 (3, 56) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,4) = 88/243 ≈ 0.362140. -/
theorem optR_3_4 : IsOptimalR (2 / 3 : ℚ) 3 4 (88 / 243 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 4
  rw [hDP_R3_0_7 (4, 176) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,5) = 296/729 ≈ 0.406036. -/
theorem optR_3_5 : IsOptimalR (2 / 3 : ℚ) 3 5 (296 / 729 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 5
  rw [hDP_R3_0_7 (5, 592) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,6) = 944/2187 ≈ 0.431642. -/
theorem optR_3_6 : IsOptimalR (2 / 3 : ℚ) 3 6 (944 / 2187 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 6
  rw [hDP_R3_0_7 (6, 1888) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,7) = 2992/6561 ≈ 0.456028. -/
theorem optR_3_7 : IsOptimalR (2 / 3 : ℚ) 3 7 (2992 / 6561 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 7
  rw [hDP_R3_0_7 (7, 5984) (by simp [valsR3_0_7])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
