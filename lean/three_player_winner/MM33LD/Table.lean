import MM33LD.DProcess

/-!
# K = 3 ranking at `p = 2/3`: exact optimal success probabilities, `N = 0, …, 40`

`optR3 (2/3) N = numer N / (6 · 3^N)` for every `N` (`optR3_two_thirds`, proved), and the
numerators for `N ≤ 40` are evaluated by the kernel (`decide +kernel`, no `native_decide`) from
the compressed D-process layers.
-/

namespace MM33K3

open NoisyTournament

/-- `IsOptimalR (2/3) 3 N (numer N / (6·3^N))` for every horizon `N` -/
theorem k3_value_two_thirds (N : ℕ) :
    IsOptimalR (2 / 3 : ℚ) 3 N ((numer N : ℚ) / (6 * 3 ^ N)) := by
  rw [← optR3_two_thirds]; exact k3_isOptimalR _ (by norm_num) (by norm_num) N

/-- numerators `6 · 3^N · P*_R(3, N)` at `p = 2/3`, `N = 0, …, 40` -/
def tblR : List ℕ := [1, 4, 16, 56, 176, 592, 1888, 5984, 19136, 59584, 188032, 583808, 1818368, 5635840, 17405440, 53775872, 165266432, 508650496, 1558509568, 4779137024, 14611312640, 44665532416, 136302862336, 415616147456, 1266152751104, 3853005733888, 11719473332224, 35605482930176, 108142612250624, 328113091575808, 995259783184384, 3016263123992576, 9138551194910720, 27668197569986560, 83742058858676224, 253318816302891008, 766017856577994752, 2315383795021250560, 6996014248071528448, 21131431020245024768, 63804881021695950848]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numer_table : (List.range 41).map numer = tblR := by
  rw [← numer_list]; decide +kernel

/-- **Exact K = 3 values at `p = 2/3`, `N ≤ 40`.** -/
theorem k3_table (N : ℕ) (hN : N < 41) :
    IsOptimalR (2 / 3 : ℚ) 3 N ((tblR.getD N 0 : ℚ) / (6 * 3 ^ N)) := by
  have h : tblR.getD N 0 = numer N := by
    rw [← numer_table, List.getD_eq_getElem _ _ (by simpa using hN)]
    simp
  rw [h]; exact k3_value_two_thirds N

theorem k3R_0 : IsOptimalR (2 / 3 : ℚ) 3 0 (1 / 6) := by
  have h := k3_table 0 (by norm_num)
  rw [show ((tblR.getD 0 0 : ℕ) : ℚ) / (6 * 3 ^ 0) = 1 / 6 by
    rw [show tblR.getD 0 0 = 1 from rfl]; norm_num] at h
  exact h

theorem k3R_1 : IsOptimalR (2 / 3 : ℚ) 3 1 (2 / 9) := by
  have h := k3_table 1 (by norm_num)
  rw [show ((tblR.getD 1 0 : ℕ) : ℚ) / (6 * 3 ^ 1) = 2 / 9 by
    rw [show tblR.getD 1 0 = 4 from rfl]; norm_num] at h
  exact h

theorem k3R_2 : IsOptimalR (2 / 3 : ℚ) 3 2 (8 / 27) := by
  have h := k3_table 2 (by norm_num)
  rw [show ((tblR.getD 2 0 : ℕ) : ℚ) / (6 * 3 ^ 2) = 8 / 27 by
    rw [show tblR.getD 2 0 = 16 from rfl]; norm_num] at h
  exact h

theorem k3R_3 : IsOptimalR (2 / 3 : ℚ) 3 3 (28 / 81) := by
  have h := k3_table 3 (by norm_num)
  rw [show ((tblR.getD 3 0 : ℕ) : ℚ) / (6 * 3 ^ 3) = 28 / 81 by
    rw [show tblR.getD 3 0 = 56 from rfl]; norm_num] at h
  exact h

theorem k3R_4 : IsOptimalR (2 / 3 : ℚ) 3 4 (88 / 243) := by
  have h := k3_table 4 (by norm_num)
  rw [show ((tblR.getD 4 0 : ℕ) : ℚ) / (6 * 3 ^ 4) = 88 / 243 by
    rw [show tblR.getD 4 0 = 176 from rfl]; norm_num] at h
  exact h

theorem k3R_5 : IsOptimalR (2 / 3 : ℚ) 3 5 (296 / 729) := by
  have h := k3_table 5 (by norm_num)
  rw [show ((tblR.getD 5 0 : ℕ) : ℚ) / (6 * 3 ^ 5) = 296 / 729 by
    rw [show tblR.getD 5 0 = 592 from rfl]; norm_num] at h
  exact h

theorem k3R_6 : IsOptimalR (2 / 3 : ℚ) 3 6 (944 / 2187) := by
  have h := k3_table 6 (by norm_num)
  rw [show ((tblR.getD 6 0 : ℕ) : ℚ) / (6 * 3 ^ 6) = 944 / 2187 by
    rw [show tblR.getD 6 0 = 1888 from rfl]; norm_num] at h
  exact h

theorem k3R_7 : IsOptimalR (2 / 3 : ℚ) 3 7 (2992 / 6561) := by
  have h := k3_table 7 (by norm_num)
  rw [show ((tblR.getD 7 0 : ℕ) : ℚ) / (6 * 3 ^ 7) = 2992 / 6561 by
    rw [show tblR.getD 7 0 = 5984 from rfl]; norm_num] at h
  exact h

theorem k3R_8 : IsOptimalR (2 / 3 : ℚ) 3 8 (9568 / 19683) := by
  have h := k3_table 8 (by norm_num)
  rw [show ((tblR.getD 8 0 : ℕ) : ℚ) / (6 * 3 ^ 8) = 9568 / 19683 by
    rw [show tblR.getD 8 0 = 19136 from rfl]; norm_num] at h
  exact h

theorem k3R_9 : IsOptimalR (2 / 3 : ℚ) 3 9 (29792 / 59049) := by
  have h := k3_table 9 (by norm_num)
  rw [show ((tblR.getD 9 0 : ℕ) : ℚ) / (6 * 3 ^ 9) = 29792 / 59049 by
    rw [show tblR.getD 9 0 = 59584 from rfl]; norm_num] at h
  exact h

theorem k3R_10 : IsOptimalR (2 / 3 : ℚ) 3 10 (94016 / 177147) := by
  have h := k3_table 10 (by norm_num)
  rw [show ((tblR.getD 10 0 : ℕ) : ℚ) / (6 * 3 ^ 10) = 94016 / 177147 by
    rw [show tblR.getD 10 0 = 188032 from rfl]; norm_num] at h
  exact h

theorem k3R_11 : IsOptimalR (2 / 3 : ℚ) 3 11 (291904 / 531441) := by
  have h := k3_table 11 (by norm_num)
  rw [show ((tblR.getD 11 0 : ℕ) : ℚ) / (6 * 3 ^ 11) = 291904 / 531441 by
    rw [show tblR.getD 11 0 = 583808 from rfl]; norm_num] at h
  exact h

theorem k3R_12 : IsOptimalR (2 / 3 : ℚ) 3 12 (909184 / 1594323) := by
  have h := k3_table 12 (by norm_num)
  rw [show ((tblR.getD 12 0 : ℕ) : ℚ) / (6 * 3 ^ 12) = 909184 / 1594323 by
    rw [show tblR.getD 12 0 = 1818368 from rfl]; norm_num] at h
  exact h

theorem k3R_13 : IsOptimalR (2 / 3 : ℚ) 3 13 (2817920 / 4782969) := by
  have h := k3_table 13 (by norm_num)
  rw [show ((tblR.getD 13 0 : ℕ) : ℚ) / (6 * 3 ^ 13) = 2817920 / 4782969 by
    rw [show tblR.getD 13 0 = 5635840 from rfl]; norm_num] at h
  exact h

theorem k3R_14 : IsOptimalR (2 / 3 : ℚ) 3 14 (8702720 / 14348907) := by
  have h := k3_table 14 (by norm_num)
  rw [show ((tblR.getD 14 0 : ℕ) : ℚ) / (6 * 3 ^ 14) = 8702720 / 14348907 by
    rw [show tblR.getD 14 0 = 17405440 from rfl]; norm_num] at h
  exact h

theorem k3R_15 : IsOptimalR (2 / 3 : ℚ) 3 15 (26887936 / 43046721) := by
  have h := k3_table 15 (by norm_num)
  rw [show ((tblR.getD 15 0 : ℕ) : ℚ) / (6 * 3 ^ 15) = 26887936 / 43046721 by
    rw [show tblR.getD 15 0 = 53775872 from rfl]; norm_num] at h
  exact h

theorem k3R_16 : IsOptimalR (2 / 3 : ℚ) 3 16 (82633216 / 129140163) := by
  have h := k3_table 16 (by norm_num)
  rw [show ((tblR.getD 16 0 : ℕ) : ℚ) / (6 * 3 ^ 16) = 82633216 / 129140163 by
    rw [show tblR.getD 16 0 = 165266432 from rfl]; norm_num] at h
  exact h

theorem k3R_17 : IsOptimalR (2 / 3 : ℚ) 3 17 (254325248 / 387420489) := by
  have h := k3_table 17 (by norm_num)
  rw [show ((tblR.getD 17 0 : ℕ) : ℚ) / (6 * 3 ^ 17) = 254325248 / 387420489 by
    rw [show tblR.getD 17 0 = 508650496 from rfl]; norm_num] at h
  exact h

theorem k3R_18 : IsOptimalR (2 / 3 : ℚ) 3 18 (779254784 / 1162261467) := by
  have h := k3_table 18 (by norm_num)
  rw [show ((tblR.getD 18 0 : ℕ) : ℚ) / (6 * 3 ^ 18) = 779254784 / 1162261467 by
    rw [show tblR.getD 18 0 = 1558509568 from rfl]; norm_num] at h
  exact h

theorem k3R_19 : IsOptimalR (2 / 3 : ℚ) 3 19 (2389568512 / 3486784401) := by
  have h := k3_table 19 (by norm_num)
  rw [show ((tblR.getD 19 0 : ℕ) : ℚ) / (6 * 3 ^ 19) = 2389568512 / 3486784401 by
    rw [show tblR.getD 19 0 = 4779137024 from rfl]; norm_num] at h
  exact h

theorem k3R_20 : IsOptimalR (2 / 3 : ℚ) 3 20 (7305656320 / 10460353203) := by
  have h := k3_table 20 (by norm_num)
  rw [show ((tblR.getD 20 0 : ℕ) : ℚ) / (6 * 3 ^ 20) = 7305656320 / 10460353203 by
    rw [show tblR.getD 20 0 = 14611312640 from rfl]; norm_num] at h
  exact h

end MM33K3
