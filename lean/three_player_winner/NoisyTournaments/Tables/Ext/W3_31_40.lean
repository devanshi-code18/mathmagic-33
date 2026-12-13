import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 3, N = 31..40 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW3_31_40 : List (ℕ × ℕ) := [(31, 3355837132107776), (32, 10121579292192768), (33, 30509552872456192), (34, 91960036572135424), (35, 277073124264665088), (36, 834664128868761600), (37, 2513815368162672640), (38, 7569004232937586688), (39, 22787758180541562880), (40, 68584356333974978560)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W3_31_40 : ∀ nv ∈ valsW3_31_40,
    hDP (α := Fin 3) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_W (phiFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiFast 3 (groupsW 3)) [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) (by native_decide)

/-- W(3,31) = 1677918566053888/1853020188851841 ≈ 0.905505. -/
theorem optW_3_31 : IsOptimalW (2 / 3 : ℚ) 3 31 (1677918566053888 / 1853020188851841 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 31
  rw [hDP_W3_31_40 (31, 3355837132107776) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,32) = 562309960677376/617673396283947 ≈ 0.910368. -/
theorem optW_3_32 : IsOptimalW (2 / 3 : ℚ) 3 32 (562309960677376 / 617673396283947 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 32
  rw [hDP_W3_31_40 (32, 10121579292192768) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,33) = 15254776436228096/16677181699666569 ≈ 0.914709. -/
theorem optW_3_33 : IsOptimalW (2 / 3 : ℚ) 3 33 (15254776436228096 / 16677181699666569 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 33
  rw [hDP_W3_31_40 (33, 30509552872456192) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,34) = 45980018286067712/50031545098999707 ≈ 0.919021. -/
theorem optW_3_34 : IsOptimalW (2 / 3 : ℚ) 3 34 (45980018286067712 / 50031545098999707 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 34
  rw [hDP_W3_31_40 (34, 91960036572135424) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,35) = 46178854044110848/50031545098999707 ≈ 0.922995. -/
theorem optW_3_35 : IsOptimalW (2 / 3 : ℚ) 3 35 (46178854044110848 / 50031545098999707 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 35
  rw [hDP_W3_31_40 (35, 277073124264665088) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,36) = 139110688144793600/150094635296999121 ≈ 0.926820. -/
theorem optW_3_36 : IsOptimalW (2 / 3 : ℚ) 3 36 (139110688144793600 / 150094635296999121 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 36
  rw [hDP_W3_31_40 (36, 834664128868761600) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,37) = 1256907684081336320/1350851717672992089 ≈ 0.930456. -/
theorem optW_3_37 : IsOptimalW (2 / 3 : ℚ) 3 37 (1256907684081336320 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 37
  rw [hDP_W3_31_40 (37, 2513815368162672640) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,38) = 3784502116468793344/4052555153018976267 ≈ 0.933856. -/
theorem optW_3_38 : IsOptimalW (2 / 3 : ℚ) 3 38 (3784502116468793344 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 38
  rw [hDP_W3_31_40 (38, 7569004232937586688) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,39) = 11393879090270781440/12157665459056928801 ≈ 0.937177. -/
theorem optW_3_39 : IsOptimalW (2 / 3 : ℚ) 3 39 (11393879090270781440 / 12157665459056928801 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 39
  rw [hDP_W3_31_40 (39, 22787758180541562880) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,40) = 34292178166987489280/36472996377170786403 ≈ 0.940207. -/
theorem optW_3_40 : IsOptimalW (2 / 3 : ℚ) 3 40 (34292178166987489280 / 36472996377170786403 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 40
  rw [hDP_W3_31_40 (40, 68584356333974978560) (by simp [valsW3_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
