import MM33LB.Basic

/-!
# Last-game lemma (winner problem)

With one game left and (unnormalised) posterior weights `w` on the orders, let
`π x = Σ_{σ : x best in σ} w σ`. If `a` maximises `π` and `b` maximises `π` over `x ≠ a`, then
every one-game continuation has value at most `p π_a + max (q π_a, p π_b)`, and the game
`a` vs `b` attains it (guess `a` if `a` wins; if `b` wins, guess `a` when `q π_a ≥ p π_b`, else
`b`). Valid for every `p` with `1/2 ≤ p ≤ 1`.
-/

namespace NoisyTournament
namespace LB

open Finset

variable {K : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (p : F)

/-- Unnormalised posterior probability that `x` is the best player. -/
def piBest (w : Equiv.Perm (Fin K) → F) (x : Fin K) : F :=
  ∑ σ ∈ univ.filter (fun σ => WinnerCorrect x σ), w σ

/-- `Σ_{σ : x best} w σ · P(i beats j | σ)`. -/
def Aw (w : Equiv.Perm (Fin K) → F) (i j x : Fin K) : F :=
  ∑ σ ∈ univ.filter (fun σ => WinnerCorrect x σ), w σ * winProb p σ i j

theorem Gw_one_game (w : Equiv.Perm (Fin K) → F) (i j : Fin K) (h : i ≠ j) (x y : Fin K) :
    Gw p payW (.game i j h (.leaf x) (.leaf y)) w = Aw p w i j x + Aw p w j i y := by
  rw [Gw_game, Gw_leaf, Gw_leaf]
  simp only [Aw, Finset.sum_filter]
  congr 1 <;> refine sum_congr rfl fun σ _ => ?_ <;> simp only [ind] <;> split_ifs <;> simp

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem winProb_add {i j : Fin K} (h : i ≠ j) (σ : Equiv.Perm (Fin K)) :
    winProb p σ i j + winProb p σ j i = 1 := by
  have hne : σ i ≠ σ j := fun e => h (σ.injective e)
  rcases lt_or_gt_of_ne hne with h1 | h1
  · rw [winProb_of_lt p h1, winProb_of_not_lt p (not_lt.2 h1.le)]; ring
  · rw [winProb_of_not_lt p (not_lt.2 h1.le), winProb_of_lt p h1]; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Aw_add (w : Equiv.Perm (Fin K) → F) {i j : Fin K} (h : i ≠ j) (x : Fin K) :
    Aw p w i j x + Aw p w j i x = piBest w x := by
  simp only [Aw, piBest, ← sum_add_distrib, ← mul_add, winProb_add p h, mul_one]

theorem Aw_le (hp : 1 - p ≤ p) (w : Equiv.Perm (Fin K) → F) (h0 : ∀ σ, 0 ≤ w σ) (i j x : Fin K) :
    Aw p w i j x ≤ p * piBest w x := by
  unfold Aw piBest
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_left (winProb_le hp σ i j) (h0 σ)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Aw_self (w : Equiv.Perm (Fin K) → F) {i j : Fin K} (h : i ≠ j) :
    Aw p w i j i = p * piBest w i := by
  unfold Aw piBest
  rw [mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hσ' : ((σ i : Fin K) : ℕ) = 0 := (Finset.mem_filter.1 hσ).2
  have hlt : σ i < σ j := by
    have hne : σ j ≠ σ i := fun e => h (σ.injective e).symm
    have : ((σ j : Fin K) : ℕ) ≠ 0 := fun e => hne (Fin.ext (by rw [e, hσ']))
    rw [Fin.lt_def]; omega
  rw [winProb_of_lt p hlt]; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem Aw_other (w : Equiv.Perm (Fin K) → F) {i j : Fin K} (h : i ≠ j) :
    Aw p w j i i = (1 - p) * piBest w i := by
  have := Aw_add p w h i
  rw [Aw_self p w h] at this
  linear_combination this

/-- **Last-game lemma.** -/
theorem lastGame (hq : 0 ≤ 1 - p) (hp : 1 - p ≤ p) (w : Equiv.Perm (Fin K) → F)
    (h0 : ∀ σ, 0 ≤ w σ) {a b : Fin K} (hab : a ≠ b) (ha : ∀ x, piBest w x ≤ piBest w a)
    (hb : ∀ x, x ≠ a → piBest w x ≤ piBest w b) :
    (∀ t : Strategy K (Fin K) 1,
        Gw p payW t w ≤ p * piBest w a + max ((1 - p) * piBest w a) (p * piBest w b)) ∧
      Gw p payW (.game a b hab (.leaf a)
          (.leaf (if p * piBest w b ≤ (1 - p) * piBest w a then a else b))) w =
        p * piBest w a + max ((1 - p) * piBest w a) (p * piBest w b) := by
  have hp0 : 0 ≤ p := by linarith
  constructor
  · intro t
    cases t with
    | game i j h l r =>
      cases l with
      | leaf x =>
        cases r with
        | leaf y =>
          rw [Gw_one_game]
          have m1 := le_max_left ((1 - p) * piBest w a) (p * piBest w b)
          have m2 := le_max_right ((1 - p) * piBest w a) (p * piBest w b)
          by_cases hxy : x = y
          · subst hxy
            rw [Aw_add p w h]
            have := ha x
            linarith
          · have e1 := Aw_le p hp w h0 i j x
            have e2 := Aw_le p hp w h0 j i y
            have hsum : piBest w x + piBest w y ≤ piBest w a + piBest w b := by
              by_cases hxa : x = a
              · subst hxa
                have := hb y (Ne.symm hxy)
                linarith
              · by_cases hya : y = a
                · subst hya
                  have := hb x hxa
                  linarith
                · have := ha x
                  have := hb y hya
                  linarith
            have := mul_le_mul_of_nonneg_left hsum hp0
            nlinarith
  · rw [Gw_one_game, Aw_self p w hab]
    split_ifs with hc
    · rw [Aw_other p w hab, max_eq_left hc]
    · rw [Aw_self p w (Ne.symm hab), max_eq_right (le_of_lt (not_le.1 hc))]

end LB
end NoisyTournament
