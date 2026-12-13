import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 3, N = 31..40 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR3_31_40 : List (ℕ × ℕ) := [(31, 3016263123992576), (32, 9138551194910720), (33, 27668197569986560), (34, 83742058858676224), (35, 253318816302891008), (36, 766017856577994752), (37, 2315383795021250560), (38, 6996014248071528448), (39, 21131431020245024768), (40, 63804881021695950848)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R3_31_40 : ∀ nv ∈ valsR3_31_40,
    hDP (α := Equiv.Perm (Fin 3)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_R (phiRFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiRFast 3 (aboveTable 3)) [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) (by native_decide)

/-- R(3,31) = 1508131561996288/1853020188851841 ≈ 0.813878. -/
theorem optR_3_31 : IsOptimalR (2 / 3 : ℚ) 3 31 (1508131561996288 / 1853020188851841 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 31
  rw [hDP_R3_31_40 (31, 3016263123992576) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,32) = 4569275597455360/5559060566555523 ≈ 0.821951. -/
theorem optR_3_32 : IsOptimalR (2 / 3 : ℚ) 3 32 (4569275597455360 / 5559060566555523 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 32
  rw [hDP_R3_31_40 (32, 9138551194910720) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,33) = 13834098784993280/16677181699666569 ≈ 0.829523. -/
theorem optR_3_33 : IsOptimalR (2 / 3 : ℚ) 3 33 (13834098784993280 / 16677181699666569 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 33
  rw [hDP_R3_31_40 (33, 27668197569986560) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,34) = 41871029429338112/50031545098999707 ≈ 0.836893. -/
theorem optR_3_34 : IsOptimalR (2 / 3 : ℚ) 3 34 (41871029429338112 / 50031545098999707 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 34
  rw [hDP_R3_31_40 (34, 83742058858676224) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,35) = 126659408151445504/150094635296999121 ≈ 0.843864. -/
theorem optR_3_35 : IsOptimalR (2 / 3 : ℚ) 3 35 (126659408151445504 / 150094635296999121 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 35
  rw [hDP_R3_31_40 (35, 253318816302891008) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,36) = 383008928288997376/450283905890997363 ≈ 0.850594. -/
theorem optR_3_36 : IsOptimalR (2 / 3 : ℚ) 3 36 (383008928288997376 / 450283905890997363 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 36
  rw [hDP_R3_31_40 (36, 766017856577994752) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,37) = 1157691897510625280/1350851717672992089 ≈ 0.857009. -/
theorem optR_3_37 : IsOptimalR (2 / 3 : ℚ) 3 37 (1157691897510625280 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 37
  rw [hDP_R3_31_40 (37, 2315383795021250560) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,38) = 3498007124035764224/4052555153018976267 ≈ 0.863161. -/
theorem optR_3_38 : IsOptimalR (2 / 3 : ℚ) 3 38 (3498007124035764224 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 38
  rw [hDP_R3_31_40 (38, 6996014248071528448) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,39) = 10565715510122512384/12157665459056928801 ≈ 0.869058. -/
theorem optR_3_39 : IsOptimalR (2 / 3 : ℚ) 3 39 (10565715510122512384 / 12157665459056928801 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 39
  rw [hDP_R3_31_40 (39, 21131431020245024768) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,40) = 31902440510847975424/36472996377170786403 ≈ 0.874687. -/
theorem optR_3_40 : IsOptimalR (2 / 3 : ℚ) 3 40 (31902440510847975424 / 36472996377170786403 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 40
  rw [hDP_R3_31_40 (40, 63804881021695950848) (by simp [valsR3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
