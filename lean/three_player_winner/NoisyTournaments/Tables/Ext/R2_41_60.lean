import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 2, N = 41..60 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR2_41_60 : List (ℕ × ℕ) := [(41, 71960147408845799424), (42, 215880442226537398272), (43, 648770135257509789696), (44, 1946310405772529369088), (45, 5847756448017514758144), (46, 17543269344052544274432), (47, 52698875055026624004096), (48, 158096625165079872012288), (49, 474830900507713380286464), (50, 1424492701523140140859392), (51, 4277719740667214734295040), (52, 12833159222001644202885120), (53, 38532758195387626439049216), (54, 115598274586162879317147648), (55, 347056137544752752471572480), (56, 1041168412634258257414717440), (57, 3125558417651992814902312960), (58, 9376675252955978444706938880), (59, 28146167999654890979847045120), (60, 84438503998964672939541135360)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R2_41_60 : ∀ nv ∈ valsR2_41_60,
    hDP (α := Equiv.Perm (Fin 2)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 1) _ (by norm_num) (canonFn_spec 2) hDP_relabel_R (phiRFast_spec 2 (by norm_num))
    (T := buildTablesPar 2 1 (phiRFast 2 (aboveTable 2)) [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]) (by native_decide)

/-- R(2,41) = 3997785967158099968/4052555153018976267 ≈ 0.986485. -/
theorem optR_2_41 : IsOptimalR (2 / 3 : ℚ) 2 41 (3997785967158099968 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 41
  rw [hDP_R2_41_60 (41, 71960147408845799424) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,42) = 3997785967158099968/4052555153018976267 ≈ 0.986485. -/
theorem optR_2_42 : IsOptimalR (2 / 3 : ℚ) 2 42 (3997785967158099968 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 42
  rw [hDP_R2_41_60 (42, 215880442226537398272) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,43) = 108128355876251631616/109418989131512359209 ≈ 0.988205. -/
theorem optR_2_43 : IsOptimalR (2 / 3 : ℚ) 2 43 (108128355876251631616 / 109418989131512359209 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 43
  rw [hDP_R2_41_60 (43, 648770135257509789696) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,44) = 108128355876251631616/109418989131512359209 ≈ 0.988205. -/
theorem optR_2_44 : IsOptimalR (2 / 3 : ℚ) 2 44 (108128355876251631616 / 109418989131512359209 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 44
  rw [hDP_R2_41_60 (44, 1946310405772529369088) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,45) = 974626074669585793024/984770902183611232881 ≈ 0.989698. -/
theorem optR_2_45 : IsOptimalR (2 / 3 : ℚ) 2 45 (974626074669585793024 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 45
  rw [hDP_R2_41_60 (45, 5847756448017514758144) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,46) = 974626074669585793024/984770902183611232881 ≈ 0.989698. -/
theorem optR_2_46 : IsOptimalR (2 / 3 : ℚ) 2 46 (974626074669585793024 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 46
  rw [hDP_R2_41_60 (46, 17543269344052544274432) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,47) = 975905093611604148224/984770902183611232881 ≈ 0.990997. -/
theorem optR_2_47 : IsOptimalR (2 / 3 : ℚ) 2 47 (975905093611604148224 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 47
  rw [hDP_R2_41_60 (47, 52698875055026624004096) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,48) = 975905093611604148224/984770902183611232881 ≈ 0.990997. -/
theorem optR_2_48 : IsOptimalR (2 / 3 : ℚ) 2 48 (975905093611604148224 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 48
  rw [hDP_R2_41_60 (48, 158096625165079872012288) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,49) = 26379494472650743349248/26588814358957503287787 ≈ 0.992128. -/
theorem optR_2_49 : IsOptimalR (2 / 3 : ℚ) 2 49 (26379494472650743349248 / 26588814358957503287787 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 49
  rw [hDP_R2_41_60 (49, 474830900507713380286464) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,50) = 26379494472650743349248/26588814358957503287787 ≈ 0.992128. -/
theorem optR_2_50 : IsOptimalR (2 / 3 : ℚ) 2 50 (26379494472650743349248 / 26588814358957503287787 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 50
  rw [hDP_R2_41_60 (50, 1424492701523140140859392) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,51) = 237651096703734151905280/239299329230617529590083 ≈ 0.993112. -/
theorem optR_2_51 : IsOptimalR (2 / 3 : ℚ) 2 51 (237651096703734151905280 / 239299329230617529590083 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 51
  rw [hDP_R2_41_60 (51, 4277719740667214734295040) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,52) = 237651096703734151905280/239299329230617529590083 ≈ 0.993112. -/
theorem optR_2_52 : IsOptimalR (2 / 3 : ℚ) 2 52 (237651096703734151905280 / 239299329230617529590083 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 52
  rw [hDP_R2_41_60 (52, 12833159222001644202885120) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,53) = 713569596210881971093504/717897987691852588770249 ≈ 0.993971. -/
theorem optR_2_53 : IsOptimalR (2 / 3 : ℚ) 2 53 (713569596210881971093504 / 717897987691852588770249 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 53
  rw [hDP_R2_41_60 (53, 38532758195387626439049216) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,54) = 713569596210881971093504/717897987691852588770249 ≈ 0.993971. -/
theorem optR_2_54 : IsOptimalR (2 / 3 : ℚ) 2 54 (713569596210881971093504 / 717897987691852588770249 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 54
  rw [hDP_R2_41_60 (54, 115598274586162879317147648) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,55) = 173528068772376376235786240/174449211009120179071170507 ≈ 0.994720. -/
theorem optR_2_55 : IsOptimalR (2 / 3 : ℚ) 2 55 (173528068772376376235786240 / 174449211009120179071170507 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 55
  rw [hDP_R2_41_60 (55, 347056137544752752471572480) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,56) = 173528068772376376235786240/174449211009120179071170507 ≈ 0.994720. -/
theorem optR_2_56 : IsOptimalR (2 / 3 : ℚ) 2 56 (173528068772376376235786240 / 174449211009120179071170507 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 56
  rw [hDP_R2_41_60 (56, 1041168412634258257414717440) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,57) = 1562779208825996407451156480/1570042899082081611640534563 ≈ 0.995374. -/
theorem optR_2_57 : IsOptimalR (2 / 3 : ℚ) 2 57 (1562779208825996407451156480 / 1570042899082081611640534563 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 57
  rw [hDP_R2_41_60 (57, 3125558417651992814902312960) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,58) = 1562779208825996407451156480/1570042899082081611640534563 ≈ 0.995374. -/
theorem optR_2_58 : IsOptimalR (2 / 3 : ℚ) 2 58 (1562779208825996407451156480 / 1570042899082081611640534563 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 58
  rw [hDP_R2_41_60 (58, 9376675252955978444706938880) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,59) = 4691027999942481829974507520/4710128697246244834921603689 ≈ 0.995945. -/
theorem optR_2_59 : IsOptimalR (2 / 3 : ℚ) 2 59 (4691027999942481829974507520 / 4710128697246244834921603689 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 59
  rw [hDP_R2_41_60 (59, 28146167999654890979847045120) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,60) = 4691027999942481829974507520/4710128697246244834921603689 ≈ 0.995945. -/
theorem optR_2_60 : IsOptimalR (2 / 3 : ℚ) 2 60 (4691027999942481829974507520 / 4710128697246244834921603689 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 60
  rw [hDP_R2_41_60 (60, 84438503998964672939541135360) (by simp [valsR2_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
