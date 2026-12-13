import NoisyTournaments.Fast

/-! Verified table: objective R, K = 2, N = 8..40 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR2_8_40 : List (ℕ × ℕ) := [(8, 10848), (9, 33664), (10, 100992), (11, 311040), (12, 933120), (13, 2858496), (14, 8575488), (15, 26165760), (16, 78497280), (17, 238786560), (18, 716359680), (19, 2173972480), (20, 6521917440), (21, 19754942464), (22, 59264827392), (23, 179239206912), (24, 537717620736), (25, 1624229085184), (26, 4872687255552), (27, 14703263481856), (28, 44109790445568), (29, 132986641711104), (30, 398959925133312), (31, 1201962666295296), (32, 3605887998885888), (33, 10857056401096704), (34, 32571169203290112), (35, 98019378044338176), (36, 294058134133014528), (37, 884553394667126784), (38, 2653660184001380352), (39, 7979511649671315456), (40, 23938534949013946368)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R2_8_40 : ∀ nv ∈ valsR2_8_40,
    hDP (α := Equiv.Perm (Fin 2)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 0) _ (by norm_num) (canonFn_spec 2) hDP_relabel_R (leafRFast_spec 2)
    (T := buildTablesPar 2 0 (leafRFast (aboveTable 2)) [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) (by native_decide)

/-- R(2,8) = 1808/2187 ≈ 0.826703. -/
theorem optR_2_8 : IsOptimalR (2 / 3 : ℚ) 2 8 (1808 / 2187 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 8
  rw [hDP_R2_8_40 (8, 10848) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,9) = 16832/19683 ≈ 0.855154. -/
theorem optR_2_9 : IsOptimalR (2 / 3 : ℚ) 2 9 (16832 / 19683 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 9
  rw [hDP_R2_8_40 (9, 33664) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,10) = 16832/19683 ≈ 0.855154. -/
theorem optR_2_10 : IsOptimalR (2 / 3 : ℚ) 2 10 (16832 / 19683 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 10
  rw [hDP_R2_8_40 (10, 100992) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,11) = 640/729 ≈ 0.877915. -/
theorem optR_2_11 : IsOptimalR (2 / 3 : ℚ) 2 11 (640 / 729 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 11
  rw [hDP_R2_8_40 (11, 311040) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,12) = 640/729 ≈ 0.877915. -/
theorem optR_2_12 : IsOptimalR (2 / 3 : ℚ) 2 12 (640 / 729 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 12
  rw [hDP_R2_8_40 (12, 933120) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,13) = 476416/531441 ≈ 0.896461. -/
theorem optR_2_13 : IsOptimalR (2 / 3 : ℚ) 2 13 (476416 / 531441 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 13
  rw [hDP_R2_8_40 (13, 2858496) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,14) = 476416/531441 ≈ 0.896461. -/
theorem optR_2_14 : IsOptimalR (2 / 3 : ℚ) 2 14 (476416 / 531441 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 14
  rw [hDP_R2_8_40 (14, 8575488) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,15) = 4360960/4782969 ≈ 0.911768. -/
theorem optR_2_15 : IsOptimalR (2 / 3 : ℚ) 2 15 (4360960 / 4782969 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 15
  rw [hDP_R2_8_40 (15, 26165760) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,16) = 4360960/4782969 ≈ 0.911768. -/
theorem optR_2_16 : IsOptimalR (2 / 3 : ℚ) 2 16 (4360960 / 4782969 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 16
  rw [hDP_R2_8_40 (16, 78497280) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,17) = 13265920/14348907 ≈ 0.924525. -/
theorem optR_2_17 : IsOptimalR (2 / 3 : ℚ) 2 17 (13265920 / 14348907 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 17
  rw [hDP_R2_8_40 (17, 238786560) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,18) = 13265920/14348907 ≈ 0.924525. -/
theorem optR_2_18 : IsOptimalR (2 / 3 : ℚ) 2 18 (13265920 / 14348907 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 18
  rw [hDP_R2_8_40 (18, 716359680) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,19) = 1086986240/1162261467 ≈ 0.935234. -/
theorem optR_2_19 : IsOptimalR (2 / 3 : ℚ) 2 19 (1086986240 / 1162261467 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 19
  rw [hDP_R2_8_40 (19, 2173972480) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,20) = 1086986240/1162261467 ≈ 0.935234. -/
theorem optR_2_20 : IsOptimalR (2 / 3 : ℚ) 2 20 (1086986240 / 1162261467 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 20
  rw [hDP_R2_8_40 (20, 6521917440) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,21) = 9877471232/10460353203 ≈ 0.944277. -/
theorem optR_2_21 : IsOptimalR (2 / 3 : ℚ) 2 21 (9877471232 / 10460353203 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 21
  rw [hDP_R2_8_40 (21, 19754942464) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,22) = 9877471232/10460353203 ≈ 0.944277. -/
theorem optR_2_22 : IsOptimalR (2 / 3 : ℚ) 2 22 (9877471232 / 10460353203 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 22
  rw [hDP_R2_8_40 (22, 59264827392) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,23) = 29873201152/31381059609 ≈ 0.951950. -/
theorem optR_2_23 : IsOptimalR (2 / 3 : ℚ) 2 23 (29873201152 / 31381059609 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 23
  rw [hDP_R2_8_40 (23, 179239206912) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,24) = 29873201152/31381059609 ≈ 0.951950. -/
theorem optR_2_24 : IsOptimalR (2 / 3 : ℚ) 2 24 (29873201152 / 31381059609 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 24
  rw [hDP_R2_8_40 (24, 537717620736) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,25) = 812114542592/847288609443 ≈ 0.958486. -/
theorem optR_2_25 : IsOptimalR (2 / 3 : ℚ) 2 25 (812114542592 / 847288609443 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 25
  rw [hDP_R2_8_40 (25, 1624229085184) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,26) = 812114542592/847288609443 ≈ 0.958486. -/
theorem optR_2_26 : IsOptimalR (2 / 3 : ℚ) 2 26 (812114542592 / 847288609443 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 26
  rw [hDP_R2_8_40 (26, 4872687255552) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,27) = 7351631740928/7625597484987 ≈ 0.964073. -/
theorem optR_2_27 : IsOptimalR (2 / 3 : ℚ) 2 27 (7351631740928 / 7625597484987 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 27
  rw [hDP_R2_8_40 (27, 14703263481856) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,28) = 7351631740928/7625597484987 ≈ 0.964073. -/
theorem optR_2_28 : IsOptimalR (2 / 3 : ℚ) 2 28 (7351631740928 / 7625597484987 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 28
  rw [hDP_R2_8_40 (28, 44109790445568) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,29) = 7388146761728/7625597484987 ≈ 0.968861. -/
theorem optR_2_29 : IsOptimalR (2 / 3 : ℚ) 2 29 (7388146761728 / 7625597484987 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 29
  rw [hDP_R2_8_40 (29, 132986641711104) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,30) = 7388146761728/7625597484987 ≈ 0.968861. -/
theorem optR_2_30 : IsOptimalR (2 / 3 : ℚ) 2 30 (7388146761728 / 7625597484987 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 30
  rw [hDP_R2_8_40 (30, 398959925133312) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,31) = 66775703683072/68630377364883 ≈ 0.972976. -/
theorem optR_2_31 : IsOptimalR (2 / 3 : ℚ) 2 31 (66775703683072 / 68630377364883 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 31
  rw [hDP_R2_8_40 (31, 1201962666295296) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,32) = 66775703683072/68630377364883 ≈ 0.972976. -/
theorem optR_2_32 : IsOptimalR (2 / 3 : ℚ) 2 32 (66775703683072 / 68630377364883 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 32
  rw [hDP_R2_8_40 (32, 3605887998885888) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,33) = 603169800060928/617673396283947 ≈ 0.976519. -/
theorem optR_2_33 : IsOptimalR (2 / 3 : ℚ) 2 33 (603169800060928 / 617673396283947 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 33
  rw [hDP_R2_8_40 (33, 10857056401096704) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,34) = 603169800060928/617673396283947 ≈ 0.976519. -/
theorem optR_2_34 : IsOptimalR (2 / 3 : ℚ) 2 34 (603169800060928 / 617673396283947 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 34
  rw [hDP_R2_8_40 (34, 32571169203290112) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,35) = 1815173667487744/1853020188851841 ≈ 0.979576. -/
theorem optR_2_35 : IsOptimalR (2 / 3 : ℚ) 2 35 (1815173667487744 / 1853020188851841 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 35
  rw [hDP_R2_8_40 (35, 98019378044338176) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,36) = 1815173667487744/1853020188851841 ≈ 0.979576. -/
theorem optR_2_36 : IsOptimalR (2 / 3 : ℚ) 2 36 (1815173667487744 / 1853020188851841 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 36
  rw [hDP_R2_8_40 (36, 294058134133014528) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,37) = 147425565777854464/150094635296999121 ≈ 0.982217. -/
theorem optR_2_37 : IsOptimalR (2 / 3 : ℚ) 2 37 (147425565777854464 / 150094635296999121 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 37
  rw [hDP_R2_8_40 (37, 884553394667126784) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,38) = 147425565777854464/150094635296999121 ≈ 0.982217. -/
theorem optR_2_38 : IsOptimalR (2 / 3 : ℚ) 2 38 (147425565777854464 / 150094635296999121 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 38
  rw [hDP_R2_8_40 (38, 2653660184001380352) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,39) = 1329918608278552576/1350851717672992089 ≈ 0.984504. -/
theorem optR_2_39 : IsOptimalR (2 / 3 : ℚ) 2 39 (1329918608278552576 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 39
  rw [hDP_R2_8_40 (39, 7979511649671315456) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,40) = 1329918608278552576/1350851717672992089 ≈ 0.984504. -/
theorem optR_2_40 : IsOptimalR (2 / 3 : ℚ) 2 40 (1329918608278552576 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 40
  rw [hDP_R2_8_40 (40, 23938534949013946368) (by simp [valsR2_8_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
