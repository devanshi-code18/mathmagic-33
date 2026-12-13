module

public import LE.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

noncomputable section

namespace LE

private def pathEquiv (n : ℕ) : (Bool × Path n) ≃ Path (n+1) where
  toFun v := Fin.cons v.1 v.2
  invFun z := (z 0, Fin.tail z)
  left_inv v := by rcases v with ⟨b,z⟩; simp
  right_inv z := by simp

lemma sum_path_zero (f : Path 0 → ℝ) : ∑ z, f z = f (fun i => Fin.elim0 i) := by
  classical
  have h : (Finset.univ : Finset (Path 0)) = {fun i => Fin.elim0 i} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  rw [h, Finset.sum_singleton]

lemma sum_path_succ {n : ℕ} (f : Path (n+1) → ℝ) :
    ∑ z, f z = (∑ z : Path n, f (Fin.cons false z)) + ∑ z : Path n, f (Fin.cons true z) := by
  classical
  rw [← (pathEquiv n).sum_comp f, Fintype.sum_prod_type]
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h]
  simp [pathEquiv]

namespace Tree
variable {Q A : Type*}

lemma weight_nonneg (θ : Q → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    {n : ℕ} (t : Tree Q A n) (z : Path n) : 0 ≤ t.weight θ z := by
  induction t with
  | leaf => simp [weight]
  | node e l r ihl ihr =>
    simp only [weight]
    split
    · exact mul_nonneg (hθ e).1 (ihr _)
    · exact mul_nonneg (sub_nonneg.mpr (hθ e).2) (ihl _)

/-- Finite path probabilities add to one, even for adaptive queries. -/
theorem weight_sum (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n) : ∑ z, t.weight θ z = 1 := by
  induction t with
  | leaf => rw [sum_path_zero]; rfl
  | node e l r ihl ihr =>
    rw [sum_path_succ]
    simp only [weight, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ihl, ihr]
    ring

/-- The additive score for deterministic, predictable time/query-dependent increments. -/
def score : {n : ℕ} → Tree Q A n → (Fin n → Q → Bool → ℝ) → Path n → ℝ
  | _, .leaf _, _, _ => 0
  | _, .node e l r, g, z => g 0 e (z 0) +
    (if z 0 then r else l).score (fun j => g j.succ) (Fin.tail z)

/-- Exact finite exponential moment under an adaptive tree.
The schedule `g` is fixed before summing over the paths. -/
theorem exp_score_moment (θ : Q → ℝ) (rate F : ℝ) {n : ℕ} (t : Tree Q A n)
    (g : Fin n → Q → Bool → ℝ)
    (hg : ∀ j e, (1 - θ e) * Real.exp (rate * g j e false) + θ e * Real.exp (rate * g j e true) = F) :
    ∑ z, t.weight θ z * Real.exp (rate * t.score g z) = F ^ n := by
  induction t with
  | leaf => rw [sum_path_zero]; simp [weight, score]
  | @node n e l r ihl ihr =>
    rw [sum_path_succ]
    simp only [weight, score, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte,
      mul_add, Real.exp_add]
    calc
      _ = ((1 - θ e) * Real.exp (rate * g 0 e false)) *
            (∑ z, l.weight θ z * Real.exp (rate * l.score (fun j => g j.succ) z)) +
          (θ e * Real.exp (rate * g 0 e true)) *
            (∑ z, r.weight θ z * Real.exp (rate * r.score (fun j => g j.succ) z)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro z _ <;> ring
      _ = F ^ (n + 1) := by
        rw [ihl _ (fun j => hg j.succ), ihr _ (fun j => hg j.succ), ← add_mul, hg 0 e, pow_succ']

end Tree

lemma truthBias_range {K : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Order K) (e : Pair K) : 0 ≤ truthBias p s e ∧ truthBias p s e ≤ 1 := by
  unfold truthBias
  split <;> constructor <;> linarith

theorem error_eq_one_sub_success {K N : ℕ} {A : Type*} [DecidableEq A]
    (p : ℝ) (t : Strategy K N A) (correct : Order K → A) :
    error p t correct = 1 - success p t correct := by
  have h : ∀ s : Order K,
      conditionalError p s t correct +
        (∑ z : Path N, if t.guess z = correct s then likelihood p s t z else 0) = 1 := by
    intro s
    unfold conditionalError
    rw [← Finset.sum_add_distrib, ← Tree.weight_sum (truthBias p s) t]
    apply Finset.sum_congr rfl
    intro z _
    split <;> simp [likelihood, *]
  have hden : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
  apply eq_sub_of_add_eq
  unfold error success
  rw [← add_div, ← Finset.sum_add_distrib]
  simp_rw [h]
  simp [Fintype.card_perm, hden]

end LE
