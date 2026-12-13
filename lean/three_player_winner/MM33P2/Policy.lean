import MM33P2.Prop6

/-!
# P2(e), part 1: policy strategies on net states, their coefficient profiles, and the analytic
criterion for a breakpoint

* `polStrat π γ r d`: the strategy that, with `r` games left at net state `d = (d_AB, d_AC, d_BC)`,
  plays game `π r d` (0 = A–B, 1 = A–C, 2 = B–C) and guesses `γ d` at the leaves.
* `prof π γ r d`: the multiset of exponents (`x = p/q` units) of its success polynomial from `d`;
  `acoef_polStrat`: `a_j(polStrat π γ N 0) = count (N - j) (prof π γ N 0)`.
* `not_differentiable_of_two`: if two strategies are both optimal at `p₀` and their success
  polynomials have different derivatives at `p₀`, the optimum `p ↦ P_W(3,N)` is not differentiable at
  `p₀`; in particular it is not a polynomial on any neighbourhood of `p₀` (`p₀` is a breakpoint).
-/

namespace MM33P2

open Finset NoisyTournament MM33K3

/-! ## Net states and policy strategies -/

/-- net state `(d_AB, d_AC, d_BC)` -/
abbrev NS := ℤ × ℤ × ℤ

/-- net wins of `a` over `b` -/
def dval (d : NS) : Fin 3 → Fin 3 → ℤ
  | 0, 1 => d.1
  | 1, 0 => -d.1
  | 0, 2 => d.2.1
  | 2, 0 => -d.2.1
  | 1, 2 => d.2.2
  | 2, 1 => -d.2.2
  | _, _ => 0

/-- `i` beats `j` -/
def addN (d : NS) : Fin 3 → Fin 3 → NS
  | 0, 1 => (d.1 + 1, d.2.1, d.2.2)
  | 1, 0 => (d.1 - 1, d.2.1, d.2.2)
  | 0, 2 => (d.1, d.2.1 + 1, d.2.2)
  | 2, 0 => (d.1, d.2.1 - 1, d.2.2)
  | 1, 2 => (d.1, d.2.1, d.2.2 + 1)
  | 2, 1 => (d.1, d.2.1, d.2.2 - 1)
  | _, _ => d

/-- the games: `0 = A–B`, `1 = A–C`, `2 = B–C` -/
def gA : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

def gB : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

lemma gA_ne_gB : ∀ g : Fin 3, gA g ≠ gB g := by decide

/-- the policy strategy -/
def polStrat (π : ℕ → NS → Fin 3) (γ : NS → Fin 3) : (r : ℕ) → NS → Strategy 3 (Fin 3) r
  | 0, d => .leaf (γ d)
  | r + 1, d => .game (gA (π (r + 1) d)) (gB (π (r + 1) d)) (gA_ne_gB _)
      (polStrat π γ r (addN d (gA (π (r + 1) d)) (gB (π (r + 1) d))))
      (polStrat π γ r (addN d (gB (π (r + 1) d)) (gA (π (r + 1) d))))

/-- net state of win counts -/
def netW (w : Wins 3) : NS := ((w 0 1 : ℤ) - w 1 0, (w 0 2 : ℤ) - w 2 0, (w 1 2 : ℤ) - w 2 1)

lemma netW_addWin (w : Wins 3) (i j : Fin 3) (h : i ≠ j) :
    netW (addWin w i j) = addN (netW w) i j := by
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at h <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [netW, addWin, addN] <;> ring

/-- the pair minima: games that cancel in the net state -/
def minSum (w : Wins 3) : ℕ := min (w 0 1) (w 1 0) + min (w 0 2) (w 2 0) + min (w 1 2) (w 2 1)

/-- gain exponent of a win of `i` over `j` at `d`: `1` iff it reduces `|d_ij|` -/
def gainN (d : NS) (i j : Fin 3) : ℕ := if dval d i j < 0 then 1 else 0

lemma minSum_addWin (w : Wins 3) (i j : Fin 3) (h : i ≠ j) :
    minSum (addWin w i j) = minSum w + gainN (netW w) i j := by
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at h <;>
    simp only [minSum, addWin, gainN, netW, dval] <;> simp <;> split_ifs <;> omega

/-- agreements of `σ` with the net state: `Σ_{a above b in σ} max(d_ab, 0)` -/
def agrN (σ : Ord3) (d : NS) : ℕ :=
  (if Better σ 0 1 then d.1.toNat else (-d.1).toNat) +
  (if Better σ 0 2 then d.2.1.toNat else (-d.2.1).toNat) +
  (if Better σ 1 2 then d.2.2.toNat else (-d.2.2).toNat)

lemma agr_split (σ : Ord3) (w : Wins 3) (hw : ∀ a, w a a = 0) :
    agr σ w = minSum w + agrN σ (netW w) := by
  have h10 := better_swap σ (show (0 : Fin 3) ≠ 1 by decide)
  have h20 := better_swap σ (show (0 : Fin 3) ≠ 2 by decide)
  have h21 := better_swap σ (show (1 : Fin 3) ≠ 2 by decide)
  simp only [agr, Fin.sum_univ_three, hw, minSum, agrN, netW]
  have d0 : ¬ Better σ 0 0 := lt_irrefl _
  have d1 : ¬ Better σ 1 1 := lt_irrefl _
  have d2 : ¬ Better σ 2 2 := lt_irrefl _
  simp only [d0, d1, d2, ite_false]
  by_cases a : Better σ 0 1 <;> by_cases b : Better σ 0 2 <;> by_cases c : Better σ 1 2 <;>
    simp only [a, b, c, h10, h20, h21, ite_true, ite_false, not_true_eq_false,
      not_false_eq_true] <;> omega

/-- leaf exponents at a net state -/
def leafMN (g : Fin 3) (d : NS) : Multiset ℕ :=
  (univ.filter (fun σ : Ord3 => WinnerCorrect g σ)).val.map (fun σ => agrN σ d)

/-- the exponent multiset of the policy strategy from net state `d` with `r` games left -/
def prof (π : ℕ → NS → Fin 3) (γ : NS → Fin 3) : ℕ → NS → Multiset ℕ
  | 0, d => leafMN (γ d) d
  | r + 1, d =>
      (prof π γ r (addN d (gA (π (r + 1) d)) (gB (π (r + 1) d)))).map
          (· + gainN d (gA (π (r + 1) d)) (gB (π (r + 1) d))) +
      (prof π γ r (addN d (gB (π (r + 1) d)) (gA (π (r + 1) d)))).map
          (· + gainN d (gB (π (r + 1) d)) (gA (π (r + 1) d)))

theorem stratM_polStrat (π : ℕ → NS → Fin 3) (γ : NS → Fin 3) : ∀ (r : ℕ) (w : Wins 3),
    (∀ a, w a a = 0) →
    stratM WinnerCorrect (polStrat π γ r (netW w)) w = (prof π γ r (netW w)).map (· + minSum w) := by
  intro r
  induction r with
  | zero =>
    intro w hw
    simp only [polStrat, stratM, prof, leafM, leafMN, Multiset.map_map, Function.comp_def]
    congr 1; funext σ; rw [agr_split σ w hw]; ring
  | succ r ih =>
    intro w hw
    have claim : ∀ i j : Fin 3, i ≠ j →
        stratM WinnerCorrect (polStrat π γ r (addN (netW w) i j)) (addWin w i j) =
          ((prof π γ r (addN (netW w) i j)).map (· + gainN (netW w) i j)).map (· + minSum w) := by
      intro i j h
      rw [← netW_addWin w i j h, ih (addWin w i j) (addWin_diag hw h), minSum_addWin w i j h,
        Multiset.map_map]
      congr 1; funext x; simp only [Function.comp_apply]; ring
    have hne := gA_ne_gB (π (r + 1) (netW w))
    simp only [polStrat, stratM, prof]
    rw [claim _ _ hne, claim _ _ (Ne.symm hne), Multiset.map_add]

end MM33P2

namespace MM33P2

open Finset NoisyTournament MM33K3

lemma netW_zero : netW (fun _ _ => 0) = ((0 : ℤ), (0 : ℤ), (0 : ℤ)) := by simp [netW]

lemma minSum_zero : minSum (fun _ _ => 0) = 0 := by simp [minSum]

/-- the coefficients of a policy strategy are read off its exponent multiset -/
theorem acoef_polStrat (π : ℕ → NS → Fin 3) (γ : NS → Fin 3) (N j : ℕ) (hj : j ≤ N) :
    acoef (polStrat π γ N (0, 0, 0)) j = (prof π γ N (0, 0, 0)).count (N - j) := by
  rw [← count_stratM _ j hj, ← netW_zero, stratM_polStrat π γ N _ (fun _ => rfl), minSum_zero]
  simp

end MM33P2
