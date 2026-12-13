import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 4, N = 21..26 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR4_21_26 : List (ℕ × ℕ) := [(21, 101627854848), (22, 315568226304), (23, 978159271936), (24, 3027420315648), (25, 9355688148992), (26, 28878741176320)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R4_21_26 : ∀ nv ∈ valsR4_21_26,
    hDP (α := Equiv.Perm (Fin 4)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 1) _ (by norm_num) (canonFn_spec 4) hDP_relabel_R (phiRFast_spec 4 (by norm_num))
    (T := buildTablesPar 4 1 (phiRFast 4 (aboveTable 4)) [21, 22, 23, 24, 25, 26]) (by native_decide)

/-- R(4,21) = 470499328/1162261467 ≈ 0.404814. -/
theorem optR_4_21 : IsOptimalR (2 / 3 : ℚ) 4 21 (470499328 / 1162261467 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 21
  rw [hDP_R4_21_26 (21, 101627854848) (by simp [valsR4_21_26])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,22) = 4382892032/10460353203 ≈ 0.419000. -/
theorem optR_4_22 : IsOptimalR (2 / 3 : ℚ) 4 22 (4382892032 / 10460353203 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 22
  rw [hDP_R4_21_26 (22, 315568226304) (by simp [valsR4_21_26])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,23) = 122269908992/282429536481 ≈ 0.432922. -/
theorem optR_4_23 : IsOptimalR (2 / 3 : ℚ) 4 23 (122269908992 / 282429536481 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 23
  rw [hDP_R4_21_26 (23, 978159271936) (by simp [valsR4_21_26])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,24) = 42047504384/94143178827 ≈ 0.446634. -/
theorem optR_4_24 : IsOptimalR (2 / 3 : ℚ) 4 24 (42047504384 / 94143178827 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 24
  rw [hDP_R4_21_26 (24, 3027420315648) (by simp [valsR4_21_26])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,25) = 1169461018624/2541865828329 ≈ 0.460080. -/
theorem optR_4_25 : IsOptimalR (2 / 3 : ℚ) 4 25 (1169461018624 / 2541865828329 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 25
  rw [hDP_R4_21_26 (25, 9355688148992) (by simp [valsR4_21_26])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,26) = 3609842647040/7625597484987 ≈ 0.473385. -/
theorem optR_4_26 : IsOptimalR (2 / 3 : ℚ) 4 26 (3609842647040 / 7625597484987 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 26
  rw [hDP_R4_21_26 (26, 28878741176320) (by simp [valsR4_21_26])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
