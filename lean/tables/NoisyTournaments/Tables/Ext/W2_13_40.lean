import NoisyTournaments.Fast

/-! Verified table: objective W, K = 2, N = 13..40 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW2_13_40 : List (ℕ × ℕ) := [(13, 2858496), (14, 8575488), (15, 26165760), (16, 78497280), (17, 238786560), (18, 716359680), (19, 2173972480), (20, 6521917440), (21, 19754942464), (22, 59264827392), (23, 179239206912), (24, 537717620736), (25, 1624229085184), (26, 4872687255552), (27, 14703263481856), (28, 44109790445568), (29, 132986641711104), (30, 398959925133312), (31, 1201962666295296), (32, 3605887998885888), (33, 10857056401096704), (34, 32571169203290112), (35, 98019378044338176), (36, 294058134133014528), (37, 884553394667126784), (38, 2653660184001380352), (39, 7979511649671315456), (40, 23938534949013946368)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W2_13_40 : ∀ nv ∈ valsW2_13_40,
    hDP (α := Fin 2) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 1) _ (by norm_num) (canonFn_spec 2) hDP_relabel_W (phiFast_spec 2 (by norm_num))
    (T := buildTablesPar 2 1 (phiFast 2 (groupsW 2)) [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) (by native_decide)

/-- W(2,13) = 476416/531441 ≈ 0.896461. -/
theorem optW_2_13 : IsOptimalW (2 / 3 : ℚ) 2 13 (476416 / 531441 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 13
  rw [hDP_W2_13_40 (13, 2858496) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,14) = 476416/531441 ≈ 0.896461. -/
theorem optW_2_14 : IsOptimalW (2 / 3 : ℚ) 2 14 (476416 / 531441 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 14
  rw [hDP_W2_13_40 (14, 8575488) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,15) = 4360960/4782969 ≈ 0.911768. -/
theorem optW_2_15 : IsOptimalW (2 / 3 : ℚ) 2 15 (4360960 / 4782969 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 15
  rw [hDP_W2_13_40 (15, 26165760) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,16) = 4360960/4782969 ≈ 0.911768. -/
theorem optW_2_16 : IsOptimalW (2 / 3 : ℚ) 2 16 (4360960 / 4782969 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 16
  rw [hDP_W2_13_40 (16, 78497280) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,17) = 13265920/14348907 ≈ 0.924525. -/
theorem optW_2_17 : IsOptimalW (2 / 3 : ℚ) 2 17 (13265920 / 14348907 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 17
  rw [hDP_W2_13_40 (17, 238786560) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,18) = 13265920/14348907 ≈ 0.924525. -/
theorem optW_2_18 : IsOptimalW (2 / 3 : ℚ) 2 18 (13265920 / 14348907 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 18
  rw [hDP_W2_13_40 (18, 716359680) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,19) = 1086986240/1162261467 ≈ 0.935234. -/
theorem optW_2_19 : IsOptimalW (2 / 3 : ℚ) 2 19 (1086986240 / 1162261467 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 19
  rw [hDP_W2_13_40 (19, 2173972480) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,20) = 1086986240/1162261467 ≈ 0.935234. -/
theorem optW_2_20 : IsOptimalW (2 / 3 : ℚ) 2 20 (1086986240 / 1162261467 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 20
  rw [hDP_W2_13_40 (20, 6521917440) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,21) = 9877471232/10460353203 ≈ 0.944277. -/
theorem optW_2_21 : IsOptimalW (2 / 3 : ℚ) 2 21 (9877471232 / 10460353203 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 21
  rw [hDP_W2_13_40 (21, 19754942464) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,22) = 9877471232/10460353203 ≈ 0.944277. -/
theorem optW_2_22 : IsOptimalW (2 / 3 : ℚ) 2 22 (9877471232 / 10460353203 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 22
  rw [hDP_W2_13_40 (22, 59264827392) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,23) = 29873201152/31381059609 ≈ 0.951950. -/
theorem optW_2_23 : IsOptimalW (2 / 3 : ℚ) 2 23 (29873201152 / 31381059609 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 23
  rw [hDP_W2_13_40 (23, 179239206912) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,24) = 29873201152/31381059609 ≈ 0.951950. -/
theorem optW_2_24 : IsOptimalW (2 / 3 : ℚ) 2 24 (29873201152 / 31381059609 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 24
  rw [hDP_W2_13_40 (24, 537717620736) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,25) = 812114542592/847288609443 ≈ 0.958486. -/
theorem optW_2_25 : IsOptimalW (2 / 3 : ℚ) 2 25 (812114542592 / 847288609443 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 25
  rw [hDP_W2_13_40 (25, 1624229085184) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,26) = 812114542592/847288609443 ≈ 0.958486. -/
theorem optW_2_26 : IsOptimalW (2 / 3 : ℚ) 2 26 (812114542592 / 847288609443 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 26
  rw [hDP_W2_13_40 (26, 4872687255552) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,27) = 7351631740928/7625597484987 ≈ 0.964073. -/
theorem optW_2_27 : IsOptimalW (2 / 3 : ℚ) 2 27 (7351631740928 / 7625597484987 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 27
  rw [hDP_W2_13_40 (27, 14703263481856) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,28) = 7351631740928/7625597484987 ≈ 0.964073. -/
theorem optW_2_28 : IsOptimalW (2 / 3 : ℚ) 2 28 (7351631740928 / 7625597484987 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 28
  rw [hDP_W2_13_40 (28, 44109790445568) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,29) = 7388146761728/7625597484987 ≈ 0.968861. -/
theorem optW_2_29 : IsOptimalW (2 / 3 : ℚ) 2 29 (7388146761728 / 7625597484987 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 29
  rw [hDP_W2_13_40 (29, 132986641711104) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,30) = 7388146761728/7625597484987 ≈ 0.968861. -/
theorem optW_2_30 : IsOptimalW (2 / 3 : ℚ) 2 30 (7388146761728 / 7625597484987 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 30
  rw [hDP_W2_13_40 (30, 398959925133312) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,31) = 66775703683072/68630377364883 ≈ 0.972976. -/
theorem optW_2_31 : IsOptimalW (2 / 3 : ℚ) 2 31 (66775703683072 / 68630377364883 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 31
  rw [hDP_W2_13_40 (31, 1201962666295296) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,32) = 66775703683072/68630377364883 ≈ 0.972976. -/
theorem optW_2_32 : IsOptimalW (2 / 3 : ℚ) 2 32 (66775703683072 / 68630377364883 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 32
  rw [hDP_W2_13_40 (32, 3605887998885888) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,33) = 603169800060928/617673396283947 ≈ 0.976519. -/
theorem optW_2_33 : IsOptimalW (2 / 3 : ℚ) 2 33 (603169800060928 / 617673396283947 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 33
  rw [hDP_W2_13_40 (33, 10857056401096704) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,34) = 603169800060928/617673396283947 ≈ 0.976519. -/
theorem optW_2_34 : IsOptimalW (2 / 3 : ℚ) 2 34 (603169800060928 / 617673396283947 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 34
  rw [hDP_W2_13_40 (34, 32571169203290112) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,35) = 1815173667487744/1853020188851841 ≈ 0.979576. -/
theorem optW_2_35 : IsOptimalW (2 / 3 : ℚ) 2 35 (1815173667487744 / 1853020188851841 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 35
  rw [hDP_W2_13_40 (35, 98019378044338176) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,36) = 1815173667487744/1853020188851841 ≈ 0.979576. -/
theorem optW_2_36 : IsOptimalW (2 / 3 : ℚ) 2 36 (1815173667487744 / 1853020188851841 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 36
  rw [hDP_W2_13_40 (36, 294058134133014528) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,37) = 147425565777854464/150094635296999121 ≈ 0.982217. -/
theorem optW_2_37 : IsOptimalW (2 / 3 : ℚ) 2 37 (147425565777854464 / 150094635296999121 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 37
  rw [hDP_W2_13_40 (37, 884553394667126784) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,38) = 147425565777854464/150094635296999121 ≈ 0.982217. -/
theorem optW_2_38 : IsOptimalW (2 / 3 : ℚ) 2 38 (147425565777854464 / 150094635296999121 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 38
  rw [hDP_W2_13_40 (38, 2653660184001380352) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,39) = 1329918608278552576/1350851717672992089 ≈ 0.984504. -/
theorem optW_2_39 : IsOptimalW (2 / 3 : ℚ) 2 39 (1329918608278552576 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 39
  rw [hDP_W2_13_40 (39, 7979511649671315456) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(2,40) = 1329918608278552576/1350851717672992089 ≈ 0.984504. -/
theorem optW_2_40 : IsOptimalW (2 / 3 : ℚ) 2 40 (1329918608278552576 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 40
  rw [hDP_W2_13_40 (40, 23938534949013946368) (by simp [valsW2_13_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
