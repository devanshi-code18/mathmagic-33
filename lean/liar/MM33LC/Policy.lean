import MM33LC.Optima

/-! Construct a full comparison tree from an online policy and count its transcript lies. -/
namespace MM33LC

structure ScoredPolicy (k : ℕ) (X : Type) where
  query : X → Query k
  next : X → Bool → X
  guess : X → Order k
  score : X → Order k → ℕ
  score_step : ∀ x b s, score (next x b) s =
    score x s + (if b = (query x).answer s then 0 else 1)

namespace ScoredPolicy
variable {k : ℕ} {X : Type} (p : ScoredPolicy k X)

def tree : ℕ → X → SortTree k
  | 0, x => .leaf (p.guess x)
  | n+1, x => .ask (p.query x) (tree n (p.next x true)) (tree n (p.next x false))

def final : ℕ → X → Oracle k → X
  | 0, x, _ => x
  | n+1, x, a =>
    final n (p.next x (a 0 (p.query x))) (fun i q => a (i+1) q)

theorem tree_height (n : ℕ) (x : X) : (p.tree n x).height = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [tree, Tree.height, ih]

theorem tree_correct_accounting (n : ℕ) (x : X) (a : Oracle k) (s : Order k) :
    ((p.tree n x).eval a).2 = p.guess (p.final n x a) ∧
    p.score (p.final n x a) s = p.score x s + lies s ((p.tree n x).eval a).1 := by
  induction n generalizing x a with
  | zero => simp [tree, final, Tree.eval]
  | succ n ih =>
    have he (b : Bool) := ih (p.next x b) (fun i q => a (i+1) q)
    cases h : a 0 (p.query x)
    · simp only [final, tree, Tree.eval, h, Bool.false_eq_true, ite_false, lies_cons]
      refine ⟨(he false).1, ?_⟩
      rw [(he false).2, p.score_step]
      omega
    · simp only [final, tree, Tree.eval, h, ite_true, lies_cons]
      refine ⟨(he true).1, ?_⟩
      rw [(he true).2, p.score_step]
      omega

/-- An inductive invariant indexed by the accumulated number of rounds holds at each horizon. -/
theorem final_invariant (P : ℕ → X → Prop) (step : ∀ t x b, P t x → P (t+1) (p.next x b))
    (n t : ℕ) (x : X) (a : Oracle k) (hx : P t x) : P (t+n) (p.final n x a) := by
  induction n generalizing t x a with
  | zero => simpa [final] using hx
  | succ n ih =>
    have h := ih (t+1) (p.next x (a 0 (p.query x))) (fun i q => a (i+1) q)
      (step t x _ hx)
    simpa [final, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- No other order stays within the lie budget at a state reached at the target horizon. -/
theorem guarantee_of_separation (x : X) (n e : ℕ) (hinit : ∀ s, p.score x s = 0)
    (hend : ∀ a s, s ≠ p.guess (p.final n x a) → e < p.score (p.final n x a) s) :
    Guarantees (p.tree n x) e := by
  intro s a h
  obtain ⟨hg, hc⟩ := p.tree_correct_accounting n x a s
  rw [hinit, Nat.zero_add] at hc
  rw [hg]
  by_contra! hf
  have hh := hend a s hf.symm
  omega

end ScoredPolicy
end MM33LC
