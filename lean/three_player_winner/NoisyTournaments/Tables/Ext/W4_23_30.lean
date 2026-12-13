import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 4, N = 23..30 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW4_23_30 : List (ℕ × ℕ) := [(23, 1718641683456), (24, 5213917045760), (25, 15836208154624), (26, 47994074130432), (27, 145578406651904), (28, 440817323366400), (29, 1335549579808768), (30, 4041014959460352)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W4_23_30 : ∀ nv ∈ valsW4_23_30,
    hDP (α := Fin 4) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 1) _ (by norm_num) (canonFn_spec 4) hDP_relabel_W (phiFast_spec 4 (by norm_num))
    (T := buildTablesPar 4 1 (phiFast 4 (groupsW 4)) [23, 24, 25, 26, 27, 28, 29, 30]) (by native_decide)

/-- W(4,23) = 71610070144/94143178827 ≈ 0.760651. -/
theorem optW_4_23 : IsOptimalW (2 / 3 : ℚ) 4 23 (71610070144 / 94143178827 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 23
  rw [hDP_W4_23_30 (23, 1718641683456) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,24) = 651739630720/847288609443 ≈ 0.769206. -/
theorem optW_4_24 : IsOptimalW (2 / 3 : ℚ) 4 24 (651739630720 / 847288609443 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 24
  rw [hDP_W4_23_30 (24, 5213917045760) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,25) = 1979526019328/2541865828329 ≈ 0.778769. -/
theorem optW_4_25 : IsOptimalW (2 / 3 : ℚ) 4 25 (1979526019328 / 2541865828329 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 25
  rw [hDP_W4_23_30 (25, 15836208154624) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,26) = 1999753088768/2541865828329 ≈ 0.786726. -/
theorem optW_4_26 : IsOptimalW (2 / 3 : ℚ) 4 26 (1999753088768 / 2541865828329 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 26
  rw [hDP_W4_23_30 (26, 47994074130432) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,27) = 18197300831488/22876792454961 ≈ 0.795448. -/
theorem optW_4_27 : IsOptimalW (2 / 3 : ℚ) 4 27 (18197300831488 / 22876792454961 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 27
  rw [hDP_W4_23_30 (27, 145578406651904) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,28) = 18367388473600/22876792454961 ≈ 0.802883. -/
theorem optW_4_28 : IsOptimalW (2 / 3 : ℚ) 4 28 (18367388473600 / 22876792454961 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 28
  rw [hDP_W4_23_30 (28, 440817323366400) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,29) = 166943697476096/205891132094649 ≈ 0.810835. -/
theorem optW_4_29 : IsOptimalW (2 / 3 : ℚ) 4 29 (166943697476096 / 205891132094649 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 29
  rw [hDP_W4_23_30 (29, 1335549579808768) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,30) = 168375623310848/205891132094649 ≈ 0.817790. -/
theorem optW_4_30 : IsOptimalW (2 / 3 : ℚ) 4 30 (168375623310848 / 205891132094649 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 30
  rw [hDP_W4_23_30 (30, 4041014959460352) (by simp [valsW4_23_30])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
