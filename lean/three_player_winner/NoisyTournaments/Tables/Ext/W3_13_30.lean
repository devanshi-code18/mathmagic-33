import NoisyTournaments.Fast

/-! Verified table: objective W, K = 3, N = 13..30 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW3_13_30 : List (ℕ × ℕ) := [(13, 7234176), (14, 22065664), (15, 67288320), (16, 204839040), (17, 622906240), (18, 1893142528), (19, 5744277504), (20, 17432839680), (21, 52804851712), (22, 160044907520), (23, 484136851968), (24, 1465623595008), (25, 4429001567232), (26, 13393259953152), (27, 40440960090112), (28, 122172592570368), (29, 368656987549696), (30, 1112750375186432)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W3_13_30 : ∀ nv ∈ valsW3_13_30,
    hDP (α := Fin 3) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_W (phiFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiFast 3 (groupsW 3)) [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]) (by native_decide)

/-- W(3,13) = 1205696/1594323 ≈ 0.756243. -/
theorem optW_3_13 : IsOptimalW (2 / 3 : ℚ) 3 13 (1205696 / 1594323 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 13
  rw [hDP_W3_13_30 (13, 7234176) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,14) = 11032832/14348907 ≈ 0.768897. -/
theorem optW_3_14 : IsOptimalW (2 / 3 : ℚ) 3 14 (11032832 / 14348907 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 14
  rw [hDP_W3_13_30 (14, 22065664) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,15) = 415360/531441 ≈ 0.781573. -/
theorem optW_3_15 : IsOptimalW (2 / 3 : ℚ) 3 15 (415360 / 531441 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 15
  rw [hDP_W3_13_30 (15, 67288320) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,16) = 34139840/43046721 ≈ 0.793088. -/
theorem optW_3_16 : IsOptimalW (2 / 3 : ℚ) 3 16 (34139840 / 43046721 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 16
  rw [hDP_W3_13_30 (16, 204839040) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,17) = 311453120/387420489 ≈ 0.803915. -/
theorem optW_3_17 : IsOptimalW (2 / 3 : ℚ) 3 17 (311453120 / 387420489 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 17
  rw [hDP_W3_13_30 (17, 622906240) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,18) = 946571264/1162261467 ≈ 0.814422. -/
theorem optW_3_18 : IsOptimalW (2 / 3 : ℚ) 3 18 (946571264 / 1162261467 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 18
  rw [hDP_W3_13_30 (18, 1893142528) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,19) = 319126528/387420489 ≈ 0.823721. -/
theorem optW_3_19 : IsOptimalW (2 / 3 : ℚ) 3 19 (319126528 / 387420489 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 19
  rw [hDP_W3_13_30 (19, 5744277504) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,20) = 2905473280/3486784401 ≈ 0.833282. -/
theorem optW_3_20 : IsOptimalW (2 / 3 : ℚ) 3 20 (2905473280 / 3486784401 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 20
  rw [hDP_W3_13_30 (20, 17432839680) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,21) = 26402425856/31381059609 ≈ 0.841349. -/
theorem optW_3_21 : IsOptimalW (2 / 3 : ℚ) 3 21 (26402425856 / 31381059609 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 21
  rw [hDP_W3_13_30 (21, 52804851712) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,22) = 80022453760/94143178827 ≈ 0.850008. -/
theorem optW_3_22 : IsOptimalW (2 / 3 : ℚ) 3 22 (80022453760 / 94143178827 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 22
  rw [hDP_W3_13_30 (22, 160044907520) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,23) = 26896491776/31381059609 ≈ 0.857093. -/
theorem optW_3_23 : IsOptimalW (2 / 3 : ℚ) 3 23 (26896491776 / 31381059609 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 23
  rw [hDP_W3_13_30 (23, 484136851968) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,24) = 81423533056/94143178827 ≈ 0.864890. -/
theorem optW_3_24 : IsOptimalW (2 / 3 : ℚ) 3 24 (81423533056 / 94143178827 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 24
  rw [hDP_W3_13_30 (24, 1465623595008) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,25) = 246055642624/282429536481 ≈ 0.871211. -/
theorem optW_3_25 : IsOptimalW (2 / 3 : ℚ) 3 25 (246055642624 / 282429536481 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 25
  rw [hDP_W3_13_30 (25, 4429001567232) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,26) = 2232209992192/2541865828329 ≈ 0.878178. -/
theorem optW_3_26 : IsOptimalW (2 / 3 : ℚ) 3 26 (2232209992192 / 2541865828329 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 26
  rw [hDP_W3_13_30 (26, 13393259953152) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,27) = 20220480045056/22876792454961 ≈ 0.883886. -/
theorem optW_3_27 : IsOptimalW (2 / 3 : ℚ) 3 27 (20220480045056 / 22876792454961 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 27
  rw [hDP_W3_13_30 (27, 40440960090112) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,28) = 20362098761728/22876792454961 ≈ 0.890077. -/
theorem optW_3_28 : IsOptimalW (2 / 3 : ℚ) 3 28 (20362098761728 / 22876792454961 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 28
  rw [hDP_W3_13_30 (28, 122172592570368) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,29) = 184328493774848/205891132094649 ≈ 0.895272. -/
theorem optW_3_29 : IsOptimalW (2 / 3 : ℚ) 3 29 (184328493774848 / 205891132094649 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 29
  rw [hDP_W3_13_30 (29, 368656987549696) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,30) = 556375187593216/617673396283947 ≈ 0.900760. -/
theorem optW_3_30 : IsOptimalW (2 / 3 : ℚ) 3 30 (556375187593216 / 617673396283947 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 30
  rw [hDP_W3_13_30 (30, 1112750375186432) (by simp [valsW3_13_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
