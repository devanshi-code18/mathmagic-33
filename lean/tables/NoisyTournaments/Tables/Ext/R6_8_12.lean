import NoisyTournaments.Fast

/-! Verified table: objective R, K = 6, N = 8..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR6_8_12 : List (ℕ × ℕ) := [(8, 65536), (9, 262144), (10, 892928), (11, 2834432), (12, 9863168)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R6_8_12 : ∀ nv ∈ valsR6_8_12,
    hDP (α := Equiv.Perm (Fin 6)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 0) _ (by norm_num) (canonFn_spec 6) hDP_relabel_R (leafRFast_spec 6)
    (T := buildTablesPar 6 0 (leafRFast (aboveTable 6)) [8, 9, 10, 11, 12]) (by native_decide)

/-- R(6,8) = 4096/295245 ≈ 0.013873. -/
theorem optR_6_8 : IsOptimalR (2 / 3 : ℚ) 6 8 (4096 / 295245 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 8
  rw [hDP_R6_8_12 (8, 65536) (by simp [valsR6_8_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,9) = 16384/885735 ≈ 0.018498. -/
theorem optR_6_9 : IsOptimalR (2 / 3 : ℚ) 6 9 (16384 / 885735 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 9
  rw [hDP_R6_8_12 (9, 262144) (by simp [valsR6_8_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,10) = 55808/2657205 ≈ 0.021003. -/
theorem optR_6_10 : IsOptimalR (2 / 3 : ℚ) 6 10 (55808 / 2657205 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 10
  rw [hDP_R6_8_12 (10, 892928) (by simp [valsR6_8_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,11) = 177152/7971615 ≈ 0.022223. -/
theorem optR_6_11 : IsOptimalR (2 / 3 : ℚ) 6 11 (177152 / 7971615 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 11
  rw [hDP_R6_8_12 (11, 2834432) (by simp [valsR6_8_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(6,12) = 616448/23914845 ≈ 0.025777. -/
theorem optR_6_12 : IsOptimalR (2 / 3 : ℚ) 6 12 (616448 / 23914845 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 12
  rw [hDP_R6_8_12 (12, 9863168) (by simp [valsR6_8_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
