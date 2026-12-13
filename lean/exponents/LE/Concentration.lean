module

public import LE.Tilt

@[expose] public section

open scoped BigOperators

noncomputable section

namespace LE.Tree
variable {Q A : Type*}

/-- Finite expectation on an adaptive binary tree. -/
def expect (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n) (f : Path n → ℝ) : ℝ :=
  ∑ z, t.weight θ z * f z

lemma expect_leaf (θ : Q → ℝ) (a : A) (f : Path 0 → ℝ) :
    (Tree.leaf a : Tree Q A 0).expect θ f = f (fun i => Fin.elim0 i) := by
  unfold expect
  rw [sum_path_zero]
  simp [weight]

lemma expect_node (θ : Q → ℝ) {n : ℕ} (e : Q) (l r : Tree Q A n) (f : Path (n+1) → ℝ) :
    (Tree.node e l r).expect θ f =
      (1 - θ e) * l.expect θ (fun z => f (Fin.cons false z)) +
      θ e * r.expect θ (fun z => f (Fin.cons true z)) := by
  unfold expect
  rw [sum_path_succ, Finset.mul_sum, Finset.mul_sum]
  simp [weight, mul_assoc]

lemma expect_const (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n) (c : ℝ) :
    t.expect θ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, weight_sum, one_mul]

lemma expect_add (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n) (f g : Path n → ℝ) :
    t.expect θ (fun z => f z + g z) = t.expect θ f + t.expect θ g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_mul (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n) (c : ℝ) (f : Path n → ℝ) :
    t.expect θ (fun z => c * f z) = c * t.expect θ f := by
  simp only [expect, Finset.mul_sum, mul_left_comm]

lemma expect_le (θ : Q → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    {n : ℕ} (t : Tree Q A n) {f g : Path n → ℝ} (h : ∀ z, f z ≤ g z) :
    t.expect θ f ≤ t.expect θ g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (weight_nonneg θ hθ t z)

private lemma expect_shift_sq (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n) (c : ℝ)
    (f : Path n → ℝ) (h : t.expect θ f = 0) :
    t.expect θ (fun z => (c + f z)^2) = c^2 + t.expect θ (fun z => (f z)^2) := by
  have hex : (fun z => (c + f z)^2) = fun z => (c^2 + (2*c)*f z) + (f z)^2 := by
    funext z; ring
  rw [hex, expect_add, expect_add, expect_const, expect_mul, h]
  ring

/-- A score with zero conditional means has zero mean, for every adaptive tree. -/
theorem centered_score_expect (θ : Q → ℝ) {n : ℕ} (t : Tree Q A n)
    (g : Fin n → Q → Bool → ℝ)
    (hg : ∀ j e, (1-θ e)*g j e false + θ e*g j e true = 0) :
    t.expect θ (t.score g) = 0 := by
  induction t with
  | leaf => simp [expect_leaf, score]
  | node e l r ihl ihr =>
    rw [expect_node]
    simp only [score, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
    rw [expect_add, expect_add, expect_const, expect_const, ihl _ (fun j => hg j.succ),
      ihr _ (fun j => hg j.succ), add_zero, add_zero, hg]

/-- Elementary finite martingale variance bound with unit conditional variances. -/
theorem centered_score_secondMoment (θ : Q → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    {n : ℕ} (t : Tree Q A n) (g : Fin n → Q → Bool → ℝ)
    (hg : ∀ j e, (1-θ e)*g j e false + θ e*g j e true = 0)
    (hv : ∀ j e, (1-θ e)*(g j e false)^2 + θ e*(g j e true)^2 ≤ 1) :
    t.expect θ (fun z => (t.score g z)^2) ≤ n := by
  induction t with
  | leaf => simp [expect_leaf, score]
  | @node n e l r ihl ihr =>
    rw [expect_node]
    simp only [score, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
    have hl := centered_score_expect θ l (fun j => g j.succ) (fun j => hg j.succ)
    have hr := centered_score_expect θ r (fun j => g j.succ) (fun j => hg j.succ)
    rw [expect_shift_sq θ l _ _ hl, expect_shift_sq θ r _ _ hr, Nat.cast_succ]
    calc
      _ ≤ (1-θ e)*((g 0 e false)^2+n) + θ e*((g 0 e true)^2+n) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hθ e).2))
          (mul_le_mul_of_nonneg_left ?_ (hθ e).1)
        · exact add_le_add_right (ihl _ (fun j => hg j.succ) (fun j => hv j.succ)) _
        · exact add_le_add_right (ihr _ (fun j => hg j.succ) (fun j => hv j.succ)) _
      _ ≤ _ := by
        have heq : (1-θ e)*((g 0 e false)^2+(n:ℝ)) + θ e*((g 0 e true)^2+(n:ℝ)) =
            (1-θ e)*(g 0 e false)^2 + θ e*(g 0 e true)^2+n := by ring
        rw [heq]
        linarith only [hv 0 e]

/-- A variance bound gives a first absolute moment bound. The use of `n+1`
also includes the case of a zero-length tree without dividing by zero. -/
theorem abs_expect_le_sqrt (θ : Q → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    {n : ℕ} (t : Tree Q A n) (f : Path n → ℝ)
    (h : t.expect θ (fun z => (f z)^2) ≤ n) :
    t.expect θ (fun z => |f z|) ≤ Real.sqrt ((n:ℝ)+1) := by
  let c := Real.sqrt ((n:ℝ)+1)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hsq : c^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hpt (z : Path n) : (2*c)*|f z| ≤ (f z)^2 + c^2 := by
    nlinarith only [sq_nonneg (|f z| - c), sq_abs (f z)]
  have hE := expect_le θ hθ t hpt
  rw [expect_mul, expect_add, expect_const] at hE
  change t.expect θ (fun z => |f z|) ≤ c
  by_contra! bad
  have hbad := mul_lt_mul_of_pos_left bad (show 0 < 2*c by positivity)
  nlinarith only [hE, hbad, hsq, h]

/-- Finite Jensen inequality for exp, from its elementary tangent bound. -/
theorem exp_expect_le (θ : Q → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    {n : ℕ} (t : Tree Q A n) (f : Path n → ℝ) :
    Real.exp (t.expect θ f) ≤ t.expect θ (fun z => Real.exp (f z)) := by
  let m := t.expect θ f
  have hpt (z : Path n) : Real.exp m + Real.exp m * (f z - m) ≤ Real.exp (f z) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f z - m)) (Real.exp_nonneg m)
    have h₀ : m + (f z - m) = f z := by ring
    rw [← Real.exp_add, h₀] at h
    linarith only [h]
  have h := expect_le θ hθ t hpt
  have heq : (fun z => Real.exp m + Real.exp m * (f z - m)) =
      (fun z => (Real.exp m - Real.exp m * m) + Real.exp m * f z) := by funext z; ring
  rw [heq, expect_add, expect_const, expect_mul] at h
  change Real.exp m ≤ _
  change Real.exp m - Real.exp m * m + Real.exp m * m ≤ _ at h
  linarith only [h]

end LE.Tree
