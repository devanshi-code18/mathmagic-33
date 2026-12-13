import MM33LC.VBObstruction

/-!
# Q4, Theorem C per K: every horizon beyond the attainment window misses the volume bound

For each `K = 3, …, 10` and every `N ≥ W_K + 1` (`W_K` = last horizon not covered by the obstruction:
12, 13, 13, 16, 20, 19, 23, 26), no horizon-`N` ranking strategy attains the volume bound, for every
`1/2 < p < 1`. Finitely many horizons use `vb_R_obs_d` with an explicit lie budget `e` (count checked
by `decide`); all larger ones use `vb_R_obstruction_large`. Kernel only (no compiled evaluation): the
sorting-number lower bounds come from the information bound `2^d < K!`.
-/

namespace NoisyTournament.Q4

open Finset

/-- `K = 3`: for every `N ≥ 13` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K3 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 13 ≤ N)
    (t : Strategy 3 (Equiv.Perm (Fin 3)) N) :
    successR p t < (((Nat.factorial 3) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 3) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 33 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 4) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 4) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 5) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 5) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 5) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 6) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 6) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 6) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 7) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 7) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 7) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 8) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 8) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 8) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 9) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 9) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 9) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 10) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 10) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 10) (d := 2) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 3 ≤ sortingNumber 3 := by
      have := sortingNumber_gt (K := 3) (d := 2) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 2) (q0 := 11) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 4`: for every `N ≥ 14` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K4 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 14 ≤ N)
    (t : Strategy 4 (Equiv.Perm (Fin 4)) N) :
    successR p t < (((Nat.factorial 4) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 4) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 28 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 3) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 3) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 3) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 4) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 4) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 4) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 4) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 5) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 5) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 5) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 5) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 6) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 6) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 6) (d := 4) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 4 ≤ sortingNumber 4 := by
      have := sortingNumber_gt (K := 4) (d := 4) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 2) (q0 := 7) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 5`: for every `N ≥ 14` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K5 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 14 ≤ N)
    (t : Strategy 5 (Equiv.Perm (Fin 5)) N) :
    successR p t < (((Nat.factorial 5) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 5) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 25 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 2) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 2) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 2) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 3) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 3) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 3) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 3) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 3) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 4) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 4) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 4) (d := 6) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 5 ≤ sortingNumber 5 := by
      have := sortingNumber_gt (K := 5) (d := 6) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 4) (q0 := 5) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 6`: for every `N ≥ 17` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K6 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 17 ≤ N)
    (t : Strategy 6 (Equiv.Perm (Fin 6)) N) :
    successR p t < (((Nat.factorial 6) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 6) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 30 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 2) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 2) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 2) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 2) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 2) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 3) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 3) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 3) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 3) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 3) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 3) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 4) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 4) (d := 9) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 6 ≤ sortingNumber 6 := by
      have := sortingNumber_gt (K := 6) (d := 9) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 3) (q0 := 5) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 7`: for every `N ≥ 21` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K7 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 21 ≤ N)
    (t : Strategy 7 (Equiv.Perm (Fin 7)) N) :
    successR p t < (((Nat.factorial 7) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 7) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 35 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 2) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 2) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 2) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 2) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 2) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 2) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 3) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 4) (d := 12) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 7 ≤ sortingNumber 7 := by
      have := sortingNumber_gt (K := 7) (d := 12) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 3) (q0 := 5) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 8`: for every `N ≥ 20` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K8 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 20 ≤ N)
    (t : Strategy 8 (Equiv.Perm (Fin 8)) N) :
    successR p t < (((Nat.factorial 8) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 8) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 40 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 1) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 1) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 1) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 1) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 2) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 8) (e := 3) (d := 15) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 8 ≤ sortingNumber 8 := by
      have := sortingNumber_gt (K := 8) (d := 15) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 3) (q0 := 5) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 9`: for every `N ≥ 24` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K9 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 24 ≤ N)
    (t : Strategy 9 (Equiv.Perm (Fin 9)) N) :
    successR p t < (((Nat.factorial 9) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 9) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 45 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 1) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 1) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 1) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 1) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 2) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 9) (e := 3) (d := 18) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 9 ≤ sortingNumber 9 := by
      have := sortingNumber_gt (K := 9) (d := 18) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 4) (q0 := 5) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t

/-- `K = 10`: for every `N ≥ 27` and every `1/2 < p < 1`, every horizon-`N` ranking strategy has
success strictly below the volume bound. -/
theorem vb_R_strict_K10 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : 27 ≤ N)
    (t : Strategy 10 (Equiv.Perm (Fin 10)) N) :
    successR p t < (((Nat.factorial 10) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 10) N (2 ^ N) := by
  rcases Nat.lt_or_ge N 50 with h | h
  · interval_cases N
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 1) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 1) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 1) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 1) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 1) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 2) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
    · exact vb_R_obs_d hp1 hp2 (K := 10) (e := 3) (d := 21) (by decide) (by decide) (by decide)
        (by decide) t
  · have hS : 10 ≤ sortingNumber 10 := by
      have := sortingNumber_gt (K := 10) (d := 21) (by decide) (by decide)
      omega
    exact vb_R_obstruction_large (r := 4) (q0 := 5) hp1 hp2 (by decide) hS (by decide) (by decide)
      (by decide) h t


/-! ## Obstructed horizons inside the attainment window -/

/-- `K = 3`: the obstruction also holds at `N ∈ {8, 11}` (inside the window). -/
theorem vb_R_strict_K3_inner {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : N = 8 ∨ N = 11)
    (t : Strategy 3 (Equiv.Perm (Fin 3)) N) :
    successR p t < (((Nat.factorial 3) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 3) N (2 ^ N) := by
  rcases hN with rfl | rfl
  · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 2) (d := 2) (by decide) (by decide) (by decide)
      (by decide) t
  · exact vb_R_obs_d hp1 hp2 (K := 3) (e := 3) (d := 2) (by decide) (by decide) (by decide)
      (by decide) t

/-- `K = 4`: the obstruction also holds at `N ∈ {8, 11, 12}` (inside the window). -/
theorem vb_R_strict_K4_inner {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : N = 8 ∨ N = 11 ∨ N = 12)
    (t : Strategy 4 (Equiv.Perm (Fin 4)) N) :
    successR p t < (((Nat.factorial 4) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 4) N (2 ^ N) := by
  rcases hN with rfl | rfl | rfl
  · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 1) (d := 4) (by decide) (by decide) (by decide)
      (by decide) t
  · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 2) (d := 4) (by decide) (by decide) (by decide)
      (by decide) t
  · exact vb_R_obs_d hp1 hp2 (K := 4) (e := 2) (d := 4) (by decide) (by decide) (by decide)
      (by decide) t

/-- `K = 5`: the obstruction also holds at `N ∈ {11}` (inside the window). -/
theorem vb_R_strict_K5_inner {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : N = 11)
    (t : Strategy 5 (Equiv.Perm (Fin 5)) N) :
    successR p t < (((Nat.factorial 5) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 5) N (2 ^ N) := by
  rcases hN with rfl
  · exact vb_R_obs_d hp1 hp2 (K := 5) (e := 1) (d := 6) (by decide) (by decide) (by decide)
      (by decide) t

/-- `K = 6`: the obstruction also holds at `N ∈ {14, 15}` (inside the window). -/
theorem vb_R_strict_K6_inner {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : N = 14 ∨ N = 15)
    (t : Strategy 6 (Equiv.Perm (Fin 6)) N) :
    successR p t < (((Nat.factorial 6) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 6) N (2 ^ N) := by
  rcases hN with rfl | rfl
  · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 1) (d := 9) (by decide) (by decide) (by decide)
      (by decide) t
  · exact vb_R_obs_d hp1 hp2 (K := 6) (e := 1) (d := 9) (by decide) (by decide) (by decide)
      (by decide) t

/-- `K = 7`: the obstruction also holds at `N ∈ {17, 18, 19}` (inside the window). -/
theorem vb_R_strict_K7_inner {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {N : ℕ} (hN : N = 17 ∨ N = 18 ∨ N = 19)
    (t : Strategy 7 (Equiv.Perm (Fin 7)) N) :
    successR p t < (((Nat.factorial 7) : ℕ) : F)⁻¹ * topSum p (Nat.factorial 7) N (2 ^ N) := by
  rcases hN with rfl | rfl | rfl
  · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 1) (d := 12) (by decide) (by decide) (by decide)
      (by decide) t
  · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 1) (d := 12) (by decide) (by decide) (by decide)
      (by decide) t
  · exact vb_R_obs_d hp1 hp2 (K := 7) (e := 1) (d := 12) (by decide) (by decide) (by decide)
      (by decide) t

end NoisyTournament.Q4
