import NoisyTournaments.Fast

/-! Verified table: objective R, K = 5, N = 8..14 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR5_8_14 : List (ℕ × ℕ) := [(8, 48128), (9, 161792), (10, 565248), (11, 1843200), (12, 6008832), (13, 19652608), (14, 64151552)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R5_8_14 : ∀ nv ∈ valsR5_8_14,
    hDP (α := Equiv.Perm (Fin 5)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 0) _ (by norm_num) (canonFn_spec 5) hDP_relabel_R (leafRFast_spec 5)
    (T := buildTablesPar 5 0 (leafRFast (aboveTable 5)) [8, 9, 10, 11, 12, 13, 14]) (by native_decide)

/-- R(5,8) = 6016/98415 ≈ 0.061129. -/
theorem optR_5_8 : IsOptimalR (2 / 3 : ℚ) 5 8 (6016 / 98415 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 8
  rw [hDP_R5_8_14 (8, 48128) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,9) = 20224/295245 ≈ 0.068499. -/
theorem optR_5_9 : IsOptimalR (2 / 3 : ℚ) 5 9 (20224 / 295245 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 9
  rw [hDP_R5_8_14 (9, 161792) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,10) = 23552/295245 ≈ 0.079771. -/
theorem optR_5_10 : IsOptimalR (2 / 3 : ℚ) 5 10 (23552 / 295245 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 10
  rw [hDP_R5_8_14 (10, 565248) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,11) = 5120/59049 ≈ 0.086708. -/
theorem optR_5_11 : IsOptimalR (2 / 3 : ℚ) 5 11 (5120 / 59049 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 11
  rw [hDP_R5_8_14 (11, 1843200) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,12) = 83456/885735 ≈ 0.094222. -/
theorem optR_5_12 : IsOptimalR (2 / 3 : ℚ) 5 12 (83456 / 885735 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 12
  rw [hDP_R5_8_14 (12, 6008832) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,13) = 2456576/23914845 ≈ 0.102722. -/
theorem optR_5_13 : IsOptimalR (2 / 3 : ℚ) 5 13 (2456576 / 23914845 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 13
  rw [hDP_R5_8_14 (13, 19652608) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,14) = 8018944/71744535 ≈ 0.111771. -/
theorem optR_5_14 : IsOptimalR (2 / 3 : ℚ) 5 14 (8018944 / 71744535 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 14
  rw [hDP_R5_8_14 (14, 64151552) (by simp [valsR5_8_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
