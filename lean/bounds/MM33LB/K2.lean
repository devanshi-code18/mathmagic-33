import MM33LB.Basic

/-!
# K = 2: exact optimum for every `N` and `p` (best-of-`N`)

`F2 n a b` is the optimal weighted value with `n` games left and weights `a` on the order
`0 > 1`, `b` on `1 > 0`. Every strategy for two players plays the same pair every game, so
`F2` is the optimum (`k2_isOptimalR`, `k2_isOptimalW`: ranking and winner coincide), with value
`P_2(N) = F2 p N 1 1 / 2`. Closed forms: `F2_closed` (sum over the number `k` of wins of player
`0` of `C(N,k) max(p^k q^(N-k), q^k p^(N-k))`), `P2_eq_majority` (majority vote, ties split),
and `P2_even_eq_odd`: `P_2(2m+2) = P_2(2m+1)`.
-/

namespace NoisyTournament
namespace LB

open Finset

section K2

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (p : F)

local notation "sw" => (Equiv.swap (0 : Fin 2) 1)

theorem perm2_univ : (univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem sum_perm2 (f : Equiv.Perm (Fin 2) → F) : ∑ σ, f σ = f 1 + f sw := by
  rw [perm2_univ, Finset.sum_pair (by decide)]

theorem perm2_cases (τ : Equiv.Perm (Fin 2)) : τ = 1 ∨ τ = sw := by
  revert τ; decide

theorem fin2_pair (i j : Fin 2) (h : i ≠ j) : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  revert i j; decide

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem wp1_01 : winProb p (1 : Equiv.Perm (Fin 2)) 0 1 = p := winProb_of_lt p (by decide)
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem wp1_10 : winProb p (1 : Equiv.Perm (Fin 2)) 1 0 = 1 - p := winProb_of_not_lt p (by decide)
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem wpsw_01 : winProb p sw 0 1 = 1 - p := winProb_of_not_lt p (by decide)
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem wpsw_10 : winProb p sw 1 0 = p := winProb_of_lt p (by decide)

/-- Optimal weighted value for two players with `n` games left. -/
def F2 : ℕ → F → F → F
  | 0, a, b => max a b
  | n + 1, a, b => F2 n (a * p) (b * (1 - p)) + F2 n (a * (1 - p)) (b * p)

theorem F2_symm : ∀ (n : ℕ) (a b : F), F2 p n a b = F2 p n b a
  | 0, a, b => max_comm a b
  | n + 1, a, b => by
      simp only [F2]
      rw [F2_symm n (a * p), F2_symm n (a * (1 - p))]
      ring

theorem Gw2_le {α : Type} (pay : α → Equiv.Perm (Fin 2) → F)
    (hleaf : ∀ (g : α) (w : Equiv.Perm (Fin 2) → F), Gw p pay (.leaf g) w ≤ max (w 1) (w sw)) :
    ∀ {n : ℕ} (t : Strategy 2 α n) (w : Equiv.Perm (Fin 2) → F),
      Gw p pay t w ≤ F2 p n (w 1) (w sw)
  | _, .leaf g, w => hleaf g w
  | _, .game i j h a b, w => by
      rw [Gw_game]
      rcases fin2_pair i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ha := Gw2_le pay hleaf a (fun σ => w σ * winProb p σ 0 1)
        have hb := Gw2_le pay hleaf b (fun σ => w σ * winProb p σ 1 0)
        simp only [wp1_01, wp1_10, wpsw_01, wpsw_10] at ha hb
        simp only [F2]
        linarith
      · have ha := Gw2_le pay hleaf a (fun σ => w σ * winProb p σ 1 0)
        have hb := Gw2_le pay hleaf b (fun σ => w σ * winProb p σ 0 1)
        simp only [wp1_01, wp1_10, wpsw_01, wpsw_10] at ha hb
        simp only [F2]
        linarith

theorem Gw2_exists {α : Type} (pay : α → Equiv.Perm (Fin 2) → F)
    (hleaf : ∀ w : Equiv.Perm (Fin 2) → F, ∃ g : α, Gw p pay (.leaf g) w = max (w 1) (w sw)) :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin 2) → F), ∃ t : Strategy 2 α n,
      Gw p pay t w = F2 p n (w 1) (w sw)
  | 0, w => by
      obtain ⟨g, hg⟩ := hleaf w
      exact ⟨.leaf g, hg⟩
  | n + 1, w => by
      obtain ⟨a, ha⟩ := Gw2_exists pay hleaf n (fun σ => w σ * winProb p σ 0 1)
      obtain ⟨b, hb⟩ := Gw2_exists pay hleaf n (fun σ => w σ * winProb p σ 1 0)
      refine ⟨.game 0 1 (by decide) a b, ?_⟩
      rw [Gw_game, ha, hb]
      simp only [wp1_01, wp1_10, wpsw_01, wpsw_10, F2]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Gw_leaf_R2 (τ : Equiv.Perm (Fin 2)) (w : Equiv.Perm (Fin 2) → F) :
    Gw p payR (.leaf τ : Strategy 2 _ 0) w = w τ := Gw_leaf_R p τ w

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Gw_leaf_W2_zero (w : Equiv.Perm (Fin 2) → F) :
    Gw p payW (.leaf 0 : Strategy 2 (Fin 2) 0) w = w 1 := by
  rw [Gw_leaf, sum_perm2]
  have h1 : WinnerCorrect (0 : Fin 2) (1 : Equiv.Perm (Fin 2)) := by decide
  have h2 : ¬ WinnerCorrect (0 : Fin 2) sw := by decide
  simp [ind, h1, h2]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Gw_leaf_W2_one (w : Equiv.Perm (Fin 2) → F) :
    Gw p payW (.leaf 1 : Strategy 2 (Fin 2) 0) w = w sw := by
  rw [Gw_leaf, sum_perm2]
  have h1 : ¬ WinnerCorrect (1 : Fin 2) (1 : Equiv.Perm (Fin 2)) := by decide
  have h2 : WinnerCorrect (1 : Fin 2) sw := by decide
  simp [ind, h1, h2]

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem factorial_two_cast : ((Nat.factorial 2 : ℕ) : F) = 2 := by norm_num [Nat.factorial]

/-- **K = 2, ranking: exact optimum** `P_R(2, N) = F2 p N 1 1 / 2` for every `p` and `N`. -/
theorem k2_isOptimalR (N : ℕ) : IsOptimalR p 2 N (F2 p N 1 1 / 2) := by
  constructor
  · intro t
    rw [successR_eq_Gw' p t]
    have := Gw2_le p payR (fun g w => by
      rw [Gw_leaf_R2]
      rcases perm2_cases g with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _) t (fun _ => 1)
    exact div_le_div_of_nonneg_right this (by norm_num)
  · obtain ⟨t, ht⟩ := Gw2_exists p payR (fun w => by
      rcases le_total (w sw) (w 1) with h | h
      · exact ⟨1, by rw [Gw_leaf_R2, max_eq_left h]⟩
      · exact ⟨sw, by rw [Gw_leaf_R2, max_eq_right h]⟩) N (fun _ => 1)
    exact ⟨t, by rw [successR_eq_Gw' p t, ht]⟩
where
  successR_eq_Gw' (p : F) {N : ℕ} (t : Strategy 2 (Equiv.Perm (Fin 2)) N) :
      success RankCorrect p t = Gw p payR t (fun _ => 1) / 2 := by
    rw [success_eq_Gw, factorial_two_cast]

/-- **K = 2, winner: exact optimum** `P_W(2, N) = F2 p N 1 1 / 2` (same as ranking). -/
theorem k2_isOptimalW (N : ℕ) : IsOptimalW p 2 N (F2 p N 1 1 / 2) := by
  have hs : ∀ (t : Strategy 2 (Fin 2) N),
      success WinnerCorrect p t = Gw p payW t (fun _ => 1) / 2 := fun t => by
    rw [success_eq_Gw, factorial_two_cast]
  constructor
  · intro t
    rw [hs]
    have := Gw2_le p payW (fun g w => by
      rcases fin2_cases g with rfl | rfl
      · rw [Gw_leaf_W2_zero]; exact le_max_left _ _
      · rw [Gw_leaf_W2_one]; exact le_max_right _ _) t (fun _ => 1)
    exact div_le_div_of_nonneg_right this (by norm_num)
  · obtain ⟨t, ht⟩ := Gw2_exists p payW (fun w => by
      rcases le_total (w sw) (w 1) with h | h
      · exact ⟨0, by rw [Gw_leaf_W2_zero, max_eq_left h]⟩
      · exact ⟨1, by rw [Gw_leaf_W2_one, max_eq_right h]⟩) N (fun _ => 1)
    exact ⟨t, by rw [hs, ht]⟩

/-! ### Closed forms -/

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem pascal_sum (h : ℕ → F) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : F) * (h (k + 1) + h k) =
      ∑ k ∈ range (n + 2), ((n + 1).choose k : F) * h k := by
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, mul_add,
    Nat.choose_zero_right]
  rw [sum_range_succ (fun k => (n.choose (k + 1) : F) * h (k + 1)) n, Nat.choose_succ_self,
    sum_range_succ' (fun k => (n.choose k : F) * h k)]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one]
  ring

/-- Composition: `n` games then `r` games. -/
theorem F2_comp (r : ℕ) : ∀ (n : ℕ) (a b : F), F2 p (n + r) a b =
    ∑ k ∈ range (n + 1), (n.choose k : F) *
      F2 p r (a * p ^ k * (1 - p) ^ (n - k)) (b * (1 - p) ^ k * p ^ (n - k))
  | 0, a, b => by simp
  | n + 1, a, b => by
      have e : n + 1 + r = (n + r) + 1 := by omega
      rw [e, F2, F2_comp r n, F2_comp r n, ← sum_add_distrib]
      rw [← pascal_sum (fun k => F2 p r (a * p ^ k * (1 - p) ^ (n + 1 - k))
        (b * (1 - p) ^ k * p ^ (n + 1 - k))) n]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by simp at hk; omega
      have e1 : n + 1 - (k + 1) = n - k := by omega
      have e2 : n + 1 - k = n - k + 1 := by omega
      simp only [e1, e2, mul_add]
      congr 2
      · congr 1 <;> ring
      · congr 1 <;> ring

/-- Closed form: `F2 n a b = Σ_k C(n,k) max(a p^k q^(n-k), b q^k p^(n-k))`. -/
theorem F2_closed (n : ℕ) (a b : F) : F2 p n a b =
    ∑ k ∈ range (n + 1), (n.choose k : F) *
      max (a * p ^ k * (1 - p) ^ (n - k)) (b * (1 - p) ^ k * p ^ (n - k)) := by
  have := F2_comp p 0 n a b
  simpa [F2] using this

theorem pow_mul_pow_le {q : F} (hq0 : 0 ≤ q) (hqp : q ≤ p) {i j : ℕ} (hij : i ≤ j) :
    p ^ i * q ^ j ≤ p ^ j * q ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hp0 : 0 ≤ p := hq0.trans hqp
  have : q ^ d ≤ p ^ d := pow_le_pow_left₀ hq0 hqp d
  calc p ^ i * q ^ (i + d) = (p ^ i * q ^ i) * q ^ d := by ring
    _ ≤ (p ^ i * q ^ i) * p ^ d := mul_le_mul_of_nonneg_left this (by positivity)
    _ = p ^ (i + d) * q ^ i := by ring

/-- **K = 2: an even final game is worthless**, `P_2(2m+2) = P_2(2m+1)`. -/
theorem F2_even_eq_odd (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    F2 p (2 * m + 2) 1 1 = F2 p (2 * m + 1) 1 1 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, F2_comp p 1 (2 * m + 1), F2_closed p (2 * m + 1)]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * m + 1 := by simp at hk; omega
  congr 1
  simp only [F2, one_mul]
  set n := 2 * m + 1 with hn
  rcases le_or_gt (m + 1) k with hkm | hkm
  · -- player 0 leads: keep guessing player 0
    have i1 := pow_mul_pow_le p hq0 hqp (i := n - k) (j := k + 1) (by omega)
    have i2 := pow_mul_pow_le p hq0 hqp (i := n - k + 1) (j := k) (by omega)
    have i3 := pow_mul_pow_le p hq0 hqp (i := n - k) (j := k) (by omega)
    rw [max_eq_left (by ring_nf; ring_nf at i1; linarith), max_eq_left (by ring_nf; ring_nf at i2; linarith),
      max_eq_left (by ring_nf; ring_nf at i3; linarith)]
    ring
  · have i1 := pow_mul_pow_le p hq0 hqp (i := k + 1) (j := n - k) (by omega)
    have i2 := pow_mul_pow_le p hq0 hqp (i := k) (j := n - k + 1) (by omega)
    have i3 := pow_mul_pow_le p hq0 hqp (i := k) (j := n - k) (by omega)
    rw [max_eq_right (by ring_nf; ring_nf at i1; linarith), max_eq_right (by ring_nf; ring_nf at i2; linarith),
      max_eq_right (by ring_nf; ring_nf at i3; linarith)]
    ring

/-- **K = 2 closed form (majority vote, ties split)**: for `1/2 ≤ p ≤ 1`,
`P_2(N) = Σ_{k > N/2} C(N,k) p^k q^(N-k) + [N even] C(N,N/2) (pq)^(N/2) / 2`. -/
theorem P2_eq_majority (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    F2 p N 1 1 / 2 =
      ∑ k ∈ (range (N + 1)).filter (fun k => N < 2 * k), (N.choose k : F) * (p ^ k * (1 - p) ^ (N - k)) +
        (if Even N then (N.choose (N / 2) : F) * (p * (1 - p)) ^ (N / 2) / 2 else 0) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  rw [F2_closed]
  simp only [one_mul]
  set f : ℕ → F := fun k =>
    (N.choose k : F) * max (p ^ k * (1 - p) ^ (N - k)) ((1 - p) ^ k * p ^ (N - k)) with hf
  set A := (range (N + 1)).filter (fun k => N < 2 * k) with hA_def
  set B := (range (N + 1)).filter (fun k => 2 * k < N) with hB_def
  set C := (range (N + 1)).filter (fun k => 2 * k = N) with hC_def
  have split : ∑ k ∈ range (N + 1), f k = ∑ k ∈ A, f k + ∑ k ∈ B, f k + ∑ k ∈ C, f k := by
    rw [← sum_filter_add_sum_filter_not (range (N + 1)) (fun k => N < 2 * k)]
    rw [← sum_filter_add_sum_filter_not ((range (N + 1)).filter (fun k => ¬ N < 2 * k))
      (fun k => 2 * k < N)]
    rw [filter_filter, filter_filter]
    have e1 : (range (N + 1)).filter (fun k => ¬ N < 2 * k ∧ 2 * k < N) = B := by
      ext k; simp only [hB_def, mem_filter, mem_range]; omega
    have e2 : (range (N + 1)).filter (fun k => ¬ N < 2 * k ∧ ¬ 2 * k < N) = C := by
      ext k; simp only [hC_def, mem_filter, mem_range]; omega
    rw [e1, e2, add_assoc]
  have hA : ∑ k ∈ A, f k = ∑ k ∈ A, (N.choose k : F) * (p ^ k * (1 - p) ^ (N - k)) := by
    refine sum_congr rfl fun k hk => ?_
    have hk2 : N < 2 * k := (mem_filter.1 hk).2
    have := pow_mul_pow_le p hq0 hqp (i := N - k) (j := k) (by omega)
    simp only [hf]
    rw [max_eq_left ((mul_comm _ _).trans_le this)]
  have hB : ∑ k ∈ B, f k = ∑ k ∈ A, (N.choose k : F) * (p ^ k * (1 - p) ^ (N - k)) := by
    have hB1 : ∑ k ∈ B, f k = ∑ k ∈ B, (N.choose k : F) * ((1 - p) ^ k * p ^ (N - k)) := by
      refine sum_congr rfl fun k hk => ?_
      have hk2 : 2 * k < N := (mem_filter.1 hk).2
      have := pow_mul_pow_le p hq0 hqp (i := k) (j := N - k) (by omega)
      simp only [hf]
      rw [max_eq_right (this.trans_eq (mul_comm _ _))]
    rw [hB1]
    refine Finset.sum_nbij' (fun k => N - k) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [hA_def, hB_def, mem_filter, mem_range] at ha ⊢; omega
    · intro a ha; simp only [hA_def, hB_def, mem_filter, mem_range] at ha ⊢; omega
    · intro a ha; simp only [hB_def, mem_filter, mem_range] at ha; omega
    · intro a ha; simp only [hA_def, mem_filter, mem_range] at ha; omega
    · intro a ha
      simp only [hB_def, mem_filter, mem_range] at ha
      have h1 : N - (N - a) = a := by omega
      simp only [h1, Nat.choose_symm (show a ≤ N by omega)]
      ring
  have hC : ∑ k ∈ C, f k = if Even N then (N.choose (N / 2) : F) * (p * (1 - p)) ^ (N / 2) else 0 := by
    by_cases he : Even N
    · obtain ⟨r, hr⟩ := he
      have hCe : C = {N / 2} := by
        ext k; simp only [hC_def, mem_filter, mem_range, mem_singleton]; omega
      rw [hCe, sum_singleton, if_pos ⟨r, hr⟩]
      simp only [hf]
      have h2 : N - N / 2 = N / 2 := by omega
      simp only [h2]
      rw [show (1 - p) ^ (N / 2) * p ^ (N / 2) = p ^ (N / 2) * (1 - p) ^ (N / 2) by ring, max_self,
        mul_pow]
    · have hCe : C = ∅ := by
        ext k; simp only [hC_def, mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _ h; exact he ⟨k, by omega⟩
      rw [hCe, sum_empty, if_neg he]
  rw [split, hA, hB, hC]
  split_ifs <;> ring

/-- `P_2(N)`: majority vote over `N` games, ties split. -/
def P2 (p : F) (N : ℕ) : F :=
  ∑ k ∈ (range (N + 1)).filter (fun k => N < 2 * k), (N.choose k : F) * (p ^ k * (1 - p) ^ (N - k)) +
    (if Even N then (N.choose (N / 2) : F) * (p * (1 - p)) ^ (N / 2) / 2 else 0)

/-- **Theorem (K = 2, exact optimum).** For every `p` with `1/2 ≤ p ≤ 1` and every horizon
`N`, the optimal ranking and winner success probabilities for two players both equal `P_2(N)`
(best-of-`N` majority vote, ties split). -/
theorem k2_exact (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    IsOptimalR p 2 N (P2 p N) ∧ IsOptimalW p 2 N (P2 p N) := by
  rw [P2, ← P2_eq_majority p hp hp1 N]
  exact ⟨k2_isOptimalR p N, k2_isOptimalW p N⟩

/-- **Theorem (K = 2).** `P_2(2m) = P_2(2m-1)` for `m ≥ 1`. -/
theorem k2_even_eq_odd (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    P2 p (2 * m) = P2 p (2 * m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [P2, P2, ← P2_eq_majority p hp hp1, ← P2_eq_majority p hp hp1,
    show 2 * (1 + m') = 2 * m' + 2 by ring, show 2 * m' + 2 - 1 = 2 * m' + 1 by omega,
    F2_even_eq_odd p hp hp1 m']

end K2

end LB
end NoisyTournament
