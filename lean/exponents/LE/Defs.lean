module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

noncomputable section

namespace LE

/-- Canonically oriented representative of an unordered pair. -/
abbrev Pair (K : ℕ) := {e : Fin K × Fin K // e.1 < e.2}

instance (K : ℕ) : Fintype (Pair K) :=
  Fintype.subtype (Finset.univ.filter (fun e : Fin K × Fin K => e.1 < e.2)) (by simp)

abbrev Order (K : ℕ) := Equiv.Perm (Fin K)

/-- The permutation sends a player to its rank; lower ranks are better. -/
def first {K : ℕ} (hK : 0 < K) (s : Order K) : Fin K := s.symm ⟨0, hK⟩

/-- `true` denotes a win by the lesser-labelled player. -/
def honest {K : ℕ} (s : Order K) (e : Pair K) : Bool :=
  decide (s e.val.1 < s e.val.2)

/-- Trees of exact horizon `N`; `left` is outcome `false`. -/
inductive Tree (Q A : Type*) : ℕ → Type _
  | leaf (guess : A) : Tree Q A 0
  | node {n : ℕ} (query : Q) (left right : Tree Q A n) : Tree Q A (n + 1)

abbrev Strategy (K N : ℕ) (A : Type*) := Tree (Pair K) A N
abbrev Path (N : ℕ) := Fin N → Bool

namespace Tree
variable {Q A B : Type*}

def guess : {N : ℕ} → Tree Q A N → Path N → A
  | _, .leaf a, _ => a
  | _, .node _ l r, z => (if z 0 then r else l).guess (Fin.tail z)

def play : {N : ℕ} → Tree Q A N → Path N → Fin N → Q
  | _, .leaf _, _, j => Fin.elim0 j
  | _, .node e l r, z, j => Fin.cases e
      (fun i => (if z 0 then r else l).play (Fin.tail z) i) j

def map (f : A → B) : {N : ℕ} → Tree Q A N → Tree Q B N
  | _, .leaf a => .leaf (f a)
  | _, .node e l r => .node e (l.map f) (r.map f)

/-- A decision tree with a real-valued conditional probability for outcome `true` at each node. -/
def weight (θ : Q → ℝ) : {N : ℕ} → Tree Q A N → Path N → ℝ
  | _, .leaf _, _ => 1
  | _, .node e l r, z =>
    if z 0 then θ e * r.weight θ (Fin.tail z) else (1 - θ e) * l.weight θ (Fin.tail z)

end Tree

def truthBias {K : ℕ} (p : ℝ) (s : Order K) (e : Pair K) : ℝ :=
  if honest s e then p else 1 - p

def likelihood {K N : ℕ} {A : Type*} (p : ℝ) (s : Order K) (t : Strategy K N A) (z : Path N) : ℝ :=
  t.weight (truthBias p s) z

def conditionalError {K N : ℕ} {A : Type*} [DecidableEq A]
    (p : ℝ) (s : Order K) (t : Strategy K N A) (correct : Order K → A) : ℝ :=
  ∑ z : Path N, if t.guess z = correct s then 0 else likelihood p s t z

def error {K N : ℕ} {A : Type*} [DecidableEq A]
    (p : ℝ) (t : Strategy K N A) (correct : Order K → A) : ℝ :=
  (∑ s : Order K, conditionalError p s t correct) / (K.factorial : ℝ)

def success {K N : ℕ} {A : Type*} [DecidableEq A]
    (p : ℝ) (t : Strategy K N A) (correct : Order K → A) : ℝ :=
  (∑ s : Order K, ∑ z : Path N, if t.guess z = correct s then likelihood p s t z else 0) /
    (K.factorial : ℝ)

end LE
