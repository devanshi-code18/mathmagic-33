import MM33P2.Theta

/-!
# Open question 2 (paper): no finite threshold description of the optimal K = 3 winner policy below `p = 2/3`

`LastGameSwitch p`: at some leaf of some strategy, whether a given game is an optimal last game
changes in every neighbourhood of `p` (inside `(1/2, 1)`). Then:

* `pk_switch`: each `p_k = θ_k/(1+θ_k)` (`k ≥ 3`) is a switch point (state "A beat B k times").
* `w3_no_finite_threshold`: for every `p₀ < 2/3` the switch points in `(p₀, 2/3)` form an infinite set;
  equivalently no finite set of `p`-thresholds describes the optimal last game on `(p₀, 2/3)`.
* `w3_no_switch_above`: there is no switch point in `(2/3, 1)` (LD's Thm 8(b)), so `2/3` is the
  supremum and the only accumulation point from above of the last-game switch points.
-/

namespace MM33P2

open NoisyTournament MM33K3 Filter Topology

/-- `p` is a switch point of the optimal last game somewhere -/
def LastGameSwitch (p : ℝ) : Prop :=
  ∃ (N : ℕ) (t : Strategy 3 (Fin 3) N) (ω : Fin N → Bool) (i j : Fin 3), i ≠ j ∧
    ∀ ε > 0, (∃ p₁, |p₁ - p| < ε ∧ 1 / 2 < p₁ ∧ p₁ < 1 ∧ IsOptGame p₁ t ω i j) ∧
             (∃ p₂, |p₂ - p| < ε ∧ 1 / 2 < p₂ ∧ p₂ < 1 ∧ ¬ IsOptGame p₂ t ω i j)

theorem pk_switch (k : ℕ) (hk : 3 ≤ k) : LastGameSwitch (pk k) := by
  obtain ⟨-, -, -, H⟩ := w3_switch_points_accumulate
  obtain ⟨b1, b2⟩ := pk_bounds hk
  refine ⟨k, allAB k, fun _ => true, 1, 2, by decide, fun ε hε => ⟨?_, ?_⟩⟩
  · exact ⟨pk k, by simpa using hε, b1, by linarith, (H k hk (pk k) b1 (by linarith) 1 2 (by decide)).1 le_rfl⟩
  · set p₂ := pk k + min (ε / 2) (1 / 6)
    have hm1 : 0 < min (ε / 2) (1 / 6) := lt_min (by linarith) (by norm_num)
    have hm2 : min (ε / 2) (1 / 6) ≤ ε / 2 := min_le_left _ _
    have hm3 : min (ε / 2) (1 / 6) ≤ 1 / 6 := min_le_right _ _
    refine ⟨p₂, ?_, by linarith, by linarith, ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [(H k hk p₂ (by linarith) (by linarith) 1 2 (by decide)).2 (by linarith)]
      decide

/-- **No finite threshold description below `2/3`.** For every `p₀ < 2/3`, infinitely many
switch points of the optimal last game lie in `(p₀, 2/3)`. -/
theorem w3_no_finite_threshold (p₀ : ℝ) (h : p₀ < 2 / 3) :
    Set.Infinite {p : ℝ | p₀ < p ∧ p < 2 / 3 ∧ LastGameSwitch p} := by
  obtain ⟨-, hmono, hlim, -⟩ := w3_switch_points_accumulate
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds h))
  set K' := max K 3
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => pk (n + K'))
  · intro a b hab
    simp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hmono (Set.mem_Ici.2 (by omega : 3 ≤ a + K')) (Set.mem_Ici.2 (by omega : 3 ≤ b + K'))
        (by omega : a + K' < b + K')
      linarith
    · have := hmono (Set.mem_Ici.2 (by omega : 3 ≤ b + K')) (Set.mem_Ici.2 (by omega : 3 ≤ a + K'))
        (by omega : b + K' < a + K')
      linarith
  · intro n
    exact ⟨hK _ (by omega), (pk_bounds (by omega)).2, pk_switch _ (by omega)⟩

/-- the same, as "no finite set of thresholds": no finite set contains every switch point in `(p₀, 2/3)` -/
theorem w3_no_finite_threshold' (p₀ : ℝ) (h : p₀ < 2 / 3) :
    ¬ ∃ S : Finset ℝ, ∀ p, p₀ < p → p < 2 / 3 → LastGameSwitch p → p ∈ S := by
  rintro ⟨S, hS⟩
  exact w3_no_finite_threshold p₀ h (S.finite_toSet.subset (fun p hp => hS p hp.1 hp.2.1 hp.2.2))

/-- for contrast: no switch point of the optimal last game in `(2/3, 1)` (LD's Theorem 8(b)) -/
theorem w3_no_switch_above (p : ℝ) (hp : 2 / 3 < p) (hp1 : p < 1) : ¬ LastGameSwitch p := by
  rintro ⟨N, t, ω, i, j, hij, H⟩
  obtain ⟨⟨p₁, h1, -, h1', o1⟩, ⟨p₂, h2, -, h2', o2⟩⟩ := H (p - 2 / 3) (by linarith)
  rw [abs_lt] at h1 h2
  exact o2 ((w3_lastGame_indep p₁ p₂ (by linarith) h1' (by linarith) h2' t ω i j hij).1 o1)

end MM33P2
