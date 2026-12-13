module

public import LE.Concentration

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE

def appendPath (m : ℕ) : {n : ℕ} → Path n → Path m → Path (m+n)
  | 0, _, y => y
  | _n+1, x, y => Fin.cons (x 0) (appendPath m (Fin.tail x) y)

lemma sum_path_append {m n : ℕ} (f : Path (m+n) → ℝ) :
    ∑ z, f z = ∑ x : Path n, ∑ y : Path m, f (appendPath m x y) := by
  induction n with
  | zero => rw [sum_path_zero]; rfl
  | succ n ih =>
      calc
        _ = (∑ z : Path (m+n), f (Fin.cons false z)) + ∑ z : Path (m+n), f (Fin.cons true z) :=
          sum_path_succ (n := m+n) f
        _ = _ := by
          rw [sum_path_succ (fun x : Path (n+1) => ∑ y, f (appendPath m x y))]
          congr 1
          · rw [ih (fun z => f (Fin.cons false z))]
            simp [appendPath]
          · rw [ih (fun z => f (Fin.cons true z))]
            simp [appendPath]

namespace Tree
variable {Q A : Type*}

/-- Take the first `n` games, keeping each complete continuation as the leaf value. -/
def cut (m : ℕ) : {n : ℕ} → Tree Q A (m+n) → Tree Q (Tree Q A m) n
  | 0, t => .leaf t
  | n+1, .node e l r => .node e (cut m l) (cut m r)

lemma guess_append {m n : ℕ} (t : Tree Q A (m+n)) (x : Path n) (y : Path m) :
    t.guess (appendPath m x y) = ((t.cut m).guess x).guess y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases t with
      | node e l r =>
          cases hx : x 0 <;> simp [appendPath, cut, guess, hx, ih]

lemma weight_append (θ : Q → ℝ) {m n : ℕ} (t : Tree Q A (m+n)) (x : Path n) (y : Path m) :
    t.weight θ (appendPath m x y) = (t.cut m).weight θ x * ((t.cut m).guess x).weight θ y := by
  induction n with
  | zero => simp [appendPath, cut, guess, weight]
  | succ n ih =>
      cases t with
      | node e l r =>
          cases hx : x 0 <;> simp [appendPath, cut, guess, weight, hx, ih, mul_assoc]

lemma score_const {n : ℕ} (t : Tree Q A n) (c : ℝ) (z : Path n) :
    t.score (fun _ _ _ => c) z = (n:ℝ)*c := by
  induction t with
  | leaf => simp [score]
  | node e l r ihl ihr =>
      cases hz : z 0 <;> simp [score, hz, ihl, ihr, Nat.cast_succ] <;> ring

lemma score_add {n : ℕ} (t : Tree Q A n) (g h : Fin n → Q → Bool → ℝ) (z : Path n) :
    t.score (fun j e o => g j e o + h j e o) z = t.score g z + t.score h z := by
  induction t with
  | leaf => simp [score]
  | node e l r ihl ihr =>
      cases hz : z 0 <;> simp [score, hz, ihl, ihr] <;> ring

lemma score_mul {n : ℕ} (t : Tree Q A n) (c : ℝ) (g : Fin n → Q → Bool → ℝ) (z : Path n) :
    t.score (fun j e o => c * g j e o) z = c * t.score g z := by
  induction t with
  | leaf => simp [score]
  | node e l r ihl ihr =>
      cases hz : z 0 <;> simp [score, hz, ihl, ihr, mul_add]

lemma score_sub {n : ℕ} (t : Tree Q A n) (g h : Fin n → Q → Bool → ℝ) (z : Path n) :
    t.score (fun j e o => g j e o - h j e o) z = t.score g z - t.score h z := by
  have heq : (fun j e o => g j e o - h j e o) =
      (fun j e o => g j e o + (-1:ℝ)*h j e o) := by funext j e o; ring
  rw [heq, score_add, score_mul]
  ring

lemma score_mono {n : ℕ} (t : Tree Q A n) (g h : Fin n → Q → Bool → ℝ)
    (hle : ∀ j e o, g j e o ≤ h j e o) (z : Path n) : t.score g z ≤ t.score h z := by
  induction t with
  | leaf => simp [score]
  | node e l r ihl ihr =>
      cases hz : z 0 <;> simp only [score, hz, Bool.false_eq_true, ↓reduceIte]
      · exact add_le_add (hle 0 e false) (ihl _ _ (fun j => hle j.succ) _)
      · exact add_le_add (hle 0 e true) (ihr _ _ (fun j => hle j.succ) _)

lemma score_sum {n : ℕ} (t : Tree Q A n) {ι : Type*} (s : Finset ι)
    (g : ι → Fin n → Q → Bool → ℝ) (z : Path n) :
    t.score (fun j e o => ∑ i ∈ s, g i j e o) z = ∑ i ∈ s, t.score (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [score_const]
  | insert i s hi ih => simp [Finset.sum_insert hi, score_add, ih]

/-- Local exponential likelihood ratios multiply along the selected path. -/
lemma weight_change (θ φ : Q → ℝ) {n : ℕ} (t : Tree Q A n) (g : Q → Bool → ℝ)
    (h0 : ∀ e, 1-θ e = (1-φ e)*Real.exp (g e false))
    (h1 : ∀ e, θ e = φ e*Real.exp (g e true)) (z : Path n) :
    t.weight θ z = t.weight φ z * Real.exp (t.score (fun _ => g) z) := by
  induction t with
  | leaf => simp [weight, score]
  | node e l r ihl ihr =>
      cases hz : z 0 <;> simp only [weight, score, hz, Bool.false_eq_true, ↓reduceIte,
        Real.exp_add]
      · rw [h0 e, ihl (Fin.tail z)]; ring
      · rw [h1 e, ihr (Fin.tail z)]; ring

end Tree
end LE
