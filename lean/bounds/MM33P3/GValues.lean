import MM33LB.GCert.GValues
import MM33P3.Data.G14Pos
import MM33P3.Data.G14Neg
import MM33P3.Data.G15Pos
import MM33P3.Data.G15Neg
import MM33P3.Data.G16SNeg
import MM33P3.Poset.Bounds

/-!
# P3: `g(14) = 35`, `g(15) = 39`, `g(16) = 43`, `47 ≤ g(17) ≤ 48`, and consequences

* `g(14)`, `g(15)`: T4's positive certificates (`checkPos`, one compiled evaluation each) and
  refutation certificates (LB's interleaved chunked check `negChunkModOK`, 8 and 4 chunks).
* `g(16)`: lower bound `g(16) ≥ g(15) + ⌊log₂ 16⌋ = 43` by L4 (kernel, from `g(15) ≥ 39`);
  upper bound from T4's 10,934,351-entry refutation certificate, checked by the split checker
  (`gNR_lt_of_split`, 40 parts, one compiled evaluation each).
* `g(17)`: `47 ≤ g(17)` by L4 from `g(16) = 43`; `g(17) ≤ 48` by counting (`2^49 > 17!`).
-/

namespace NoisyTournament.P3

open NoisyTournament.LB NoisyTournament.LB.GCert

theorem g14_eq : gNR 14 = 35 := by
  have := g14_ge; have := g14_lt; omega

theorem g15_eq : gNR 15 = 39 := by
  have := g15_ge; have := g15_lt; omega

/-- `g(16) ≥ 43`, from `g(15) ≥ 39` and L4 (`⌊log₂ 16⌋ = 4`). -/
theorem g16_ge : 43 ≤ gNR 16 := by
  have h : gNR 15 + Nat.log 2 16 ≤ gNR 16 := gNR_succ_ge 15
  have h4 : Nat.log 2 16 = 4 := by
    rw [show 16 = 2 ^ 4 by norm_num, Nat.log_pow (by norm_num)]
  have := g15_ge
  omega

theorem g16_eq : gNR 16 = 43 := by
  have := g16_ge; have := g16_lt_split; omega

/-- `47 ≤ g(17) ≤ 48`: L4 from `g(16) = 43` (`⌊log₂ 17⌋ = 4`), and counting (`17! < 2^49`). -/
theorem g17_bounds : 47 ≤ gNR 17 ∧ gNR 17 ≤ 48 := by
  constructor
  · have h : gNR 16 + Nat.log 2 17 ≤ gNR 17 := gNR_succ_ge 16
    have h4 : Nat.log 2 17 = 4 := by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num
    have := g16_ge
    omega
  · have : gNR 17 < 49 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
    omega

/-- **The values `g(2), …, g(16)`.** -/
theorem gValues_2_16 :
    gNR 2 = 1 ∧ gNR 3 = 2 ∧ gNR 4 = 4 ∧ gNR 5 = 6 ∧ gNR 6 = 9 ∧ gNR 7 = 11 ∧ gNR 8 = 14 ∧
      gNR 9 = 18 ∧ gNR 10 = 21 ∧ gNR 11 = 24 ∧ gNR 12 = 28 ∧ gNR 13 = 31 ∧ gNR 14 = 35 ∧
      gNR 15 = 39 ∧ gNR 16 = 43 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := gValues_2_13
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, g14_eq, g15_eq, g16_eq⟩

/-- **No constant `c`.** There is no real `c` with `g(K) = ⌊log₂ (K!/c)⌋` for all `K ≥ 3`. -/
theorem no_constant_c :
    ¬ ∃ c : ℝ, ∀ K : ℕ, 3 ≤ K → (gNR K : ℤ) = ⌊Real.logb 2 ((K.factorial : ℝ) / c)⌋ :=
  no_constant_c_of gValues_2_13.2.2.2.2.2.2.2.1 g13_eq

theorem log2_factorial_values :
    Nat.log 2 (Nat.factorial 2) = 1 ∧ Nat.log 2 (Nat.factorial 3) = 2 ∧
    Nat.log 2 (Nat.factorial 4) = 4 ∧ Nat.log 2 (Nat.factorial 5) = 6 ∧
    Nat.log 2 (Nat.factorial 6) = 9 ∧ Nat.log 2 (Nat.factorial 7) = 12 ∧
    Nat.log 2 (Nat.factorial 8) = 15 ∧ Nat.log 2 (Nat.factorial 9) = 18 ∧
    Nat.log 2 (Nat.factorial 10) = 21 ∧ Nat.log 2 (Nat.factorial 11) = 25 ∧
    Nat.log 2 (Nat.factorial 12) = 28 ∧ Nat.log 2 (Nat.factorial 13) = 32 ∧
    Nat.log 2 (Nat.factorial 14) = 36 ∧ Nat.log 2 (Nat.factorial 15) = 40 ∧
    Nat.log 2 (Nat.factorial 16) = 44 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Nat.log_eq_iff (by norm_num)]; norm_num [Nat.factorial])

/-- For `2 ≤ K ≤ 16`: `g(K) = ⌊log₂ K!⌋ − [K ∈ {7, 8, 11, 13, 14, 15, 16}]`. -/
theorem g_eq_floor_log_sub (K : ℕ) (h2 : 2 ≤ K) (h16 : K ≤ 16) :
    gNR K = Nat.log 2 (Nat.factorial K) - (if K ∈ ({7, 8, 11, 13, 14, 15, 16} : Finset ℕ) then 1 else 0) := by
  obtain ⟨g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := gValues_2_16
  obtain ⟨l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := log2_factorial_values
  interval_cases K <;> simp_all

theorem log2_values :
    Nat.log 2 3 = 1 ∧ Nat.log 2 4 = 2 ∧ Nat.log 2 5 = 2 ∧ Nat.log 2 6 = 2 ∧ Nat.log 2 7 = 2 ∧
    Nat.log 2 8 = 3 ∧ Nat.log 2 9 = 3 ∧ Nat.log 2 10 = 3 ∧ Nat.log 2 11 = 3 ∧ Nat.log 2 12 = 3 ∧
    Nat.log 2 13 = 3 ∧ Nat.log 2 14 = 3 ∧ Nat.log 2 15 = 3 ∧ Nat.log 2 16 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Nat.log_eq_iff (by norm_num)]; norm_num)

/-- For `3 ≤ K ≤ 16`: `g(K) = g(K − 1) + ⌊log₂ K⌋ + [K ∈ {6, 9, 12, 14, 15}]`. -/
theorem g_succ_formula (K : ℕ) (h3 : 3 ≤ K) (h16 : K ≤ 16) :
    gNR K = gNR (K - 1) + Nat.log 2 K + (if K ∈ ({6, 9, 12, 14, 15} : Finset ℕ) then 1 else 0) := by
  obtain ⟨g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := gValues_2_16
  obtain ⟨l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := log2_values
  interval_cases K <;> simp_all

end NoisyTournament.P3
