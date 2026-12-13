import NoisyTournaments.Fast

/-! Verified table: objective R, K = 3, N = 8..30 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR3_8_30 : List (ℕ × ℕ) := [(8, 19136), (9, 59584), (10, 188032), (11, 583808), (12, 1818368), (13, 5635840), (14, 17405440), (15, 53775872), (16, 165266432), (17, 508650496), (18, 1558509568), (19, 4779137024), (20, 14611312640), (21, 44665532416), (22, 136302862336), (23, 415616147456), (24, 1266152751104), (25, 3853005733888), (26, 11719473332224), (27, 35605482930176), (28, 108142612250624), (29, 328113091575808), (30, 995259783184384)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R3_8_30 : ∀ nv ∈ valsR3_8_30,
    hDP (α := Equiv.Perm (Fin 3)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 0) _ (by norm_num) (canonFn_spec 3) hDP_relabel_R (leafRFast_spec 3)
    (T := buildTablesPar 3 0 (leafRFast (aboveTable 3)) [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]) (by native_decide)

/-- R(3,8) = 9568/19683 ≈ 0.486105. -/
theorem optR_3_8 : IsOptimalR (2 / 3 : ℚ) 3 8 (9568 / 19683 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 8
  rw [hDP_R3_8_30 (8, 19136) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,9) = 29792/59049 ≈ 0.504530. -/
theorem optR_3_9 : IsOptimalR (2 / 3 : ℚ) 3 9 (29792 / 59049 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 9
  rw [hDP_R3_8_30 (9, 59584) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,10) = 94016/177147 ≈ 0.530723. -/
theorem optR_3_10 : IsOptimalR (2 / 3 : ℚ) 3 10 (94016 / 177147 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 10
  rw [hDP_R3_8_30 (10, 188032) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,11) = 291904/531441 ≈ 0.549269. -/
theorem optR_3_11 : IsOptimalR (2 / 3 : ℚ) 3 11 (291904 / 531441 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 11
  rw [hDP_R3_8_30 (11, 583808) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,12) = 909184/1594323 ≈ 0.570263. -/
theorem optR_3_12 : IsOptimalR (2 / 3 : ℚ) 3 12 (909184 / 1594323 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 12
  rw [hDP_R3_8_30 (12, 1818368) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,13) = 2817920/4782969 ≈ 0.589157. -/
theorem optR_3_13 : IsOptimalR (2 / 3 : ℚ) 3 13 (2817920 / 4782969 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 13
  rw [hDP_R3_8_30 (13, 5635840) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,14) = 8702720/14348907 ≈ 0.606508. -/
theorem optR_3_14 : IsOptimalR (2 / 3 : ℚ) 3 14 (8702720 / 14348907 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 14
  rw [hDP_R3_8_30 (14, 17405440) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,15) = 26887936/43046721 ≈ 0.624622. -/
theorem optR_3_15 : IsOptimalR (2 / 3 : ℚ) 3 15 (26887936 / 43046721 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 15
  rw [hDP_R3_8_30 (15, 53775872) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,16) = 82633216/129140163 ≈ 0.639872. -/
theorem optR_3_16 : IsOptimalR (2 / 3 : ℚ) 3 16 (82633216 / 129140163 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 16
  rw [hDP_R3_8_30 (16, 165266432) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,17) = 254325248/387420489 ≈ 0.656458. -/
theorem optR_3_17 : IsOptimalR (2 / 3 : ℚ) 3 17 (254325248 / 387420489 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 17
  rw [hDP_R3_8_30 (17, 508650496) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,18) = 779254784/1162261467 ≈ 0.670464. -/
theorem optR_3_18 : IsOptimalR (2 / 3 : ℚ) 3 18 (779254784 / 1162261467 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 18
  rw [hDP_R3_8_30 (18, 1558509568) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,19) = 2389568512/3486784401 ≈ 0.685322. -/
theorem optR_3_19 : IsOptimalR (2 / 3 : ℚ) 3 19 (2389568512 / 3486784401 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 19
  rw [hDP_R3_8_30 (19, 4779137024) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,20) = 7305656320/10460353203 ≈ 0.698414. -/
theorem optR_3_20 : IsOptimalR (2 / 3 : ℚ) 3 20 (7305656320 / 10460353203 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 20
  rw [hDP_R3_8_30 (20, 14611312640) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,21) = 22332766208/31381059609 ≈ 0.711664. -/
theorem optR_3_21 : IsOptimalR (2 / 3 : ℚ) 3 21 (22332766208 / 31381059609 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 21
  rw [hDP_R3_8_30 (21, 44665532416) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,22) = 68151431168/94143178827 ≈ 0.723913. -/
theorem optR_3_22 : IsOptimalR (2 / 3 : ℚ) 3 22 (68151431168 / 94143178827 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 22
  rw [hDP_R3_8_30 (22, 136302862336) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,23) = 207808073728/282429536481 ≈ 0.735787. -/
theorem optR_3_23 : IsOptimalR (2 / 3 : ℚ) 3 23 (207808073728 / 282429536481 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 23
  rw [hDP_R3_8_30 (23, 415616147456) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,24) = 633076375552/847288609443 ≈ 0.747179. -/
theorem optR_3_24 : IsOptimalR (2 / 3 : ℚ) 3 24 (633076375552 / 847288609443 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 24
  rw [hDP_R3_8_30 (24, 1266152751104) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,25) = 1926502866944/2541865828329 ≈ 0.757909. -/
theorem optR_3_25 : IsOptimalR (2 / 3 : ℚ) 3 25 (1926502866944 / 2541865828329 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 25
  rw [hDP_R3_8_30 (25, 3853005733888) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,26) = 5859736666112/7625597484987 ≈ 0.768430. -/
theorem optR_3_26 : IsOptimalR (2 / 3 : ℚ) 3 26 (5859736666112 / 7625597484987 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 26
  rw [hDP_R3_8_30 (26, 11719473332224) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,27) = 17802741465088/22876792454961 ≈ 0.778201. -/
theorem optR_3_27 : IsOptimalR (2 / 3 : ℚ) 3 27 (17802741465088 / 22876792454961 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 27
  rw [hDP_R3_8_30 (27, 35605482930176) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,28) = 54071306125312/68630377364883 ≈ 0.787863. -/
theorem optR_3_28 : IsOptimalR (2 / 3 : ℚ) 3 28 (54071306125312 / 68630377364883 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 28
  rw [hDP_R3_8_30 (28, 108142612250624) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,29) = 164056545787904/205891132094649 ≈ 0.796812. -/
theorem optR_3_29 : IsOptimalR (2 / 3 : ℚ) 3 29 (164056545787904 / 205891132094649 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 29
  rw [hDP_R3_8_30 (29, 328113091575808) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,30) = 497629891592192/617673396283947 ≈ 0.805652. -/
theorem optR_3_30 : IsOptimalR (2 / 3 : ℚ) 3 30 (497629891592192 / 617673396283947 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 30
  rw [hDP_R3_8_30 (30, 995259783184384) (by simp [valsR3_8_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
