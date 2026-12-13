import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! Decision-tree model for noisy comparisons. An order lists players best first. -/
namespace MM33LC

abbrev Order (k : ℕ) := Equiv.Perm (Fin k)
abbrev Query (k : ℕ) := { p : Fin k × Fin k // p.1 < p.2 }

namespace Query

variable {k : ℕ}

def mkPair (a b : Fin k) (h : a ≠ b) : Query k :=
  if hab : a < b then ⟨(a, b), hab⟩ else
    ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm h)⟩

/-- `true` means the smaller player label wins; `false` means the larger wins. -/
def answer (q : Query k) (σ : Order k) : Bool := decide (σ.symm q.val.1 < σ.symm q.val.2)

end Query

abbrev Reply (k : ℕ) := Query k × Bool
abbrev Oracle (k : ℕ) := ℕ → Query k → Bool

inductive Tree (k : ℕ) (α : Type) where
  | leaf : α → Tree k α
  | ask : Query k → Tree k α → Tree k α → Tree k α

namespace Tree

variable {k : ℕ} {α : Type}

def height : Tree k α → ℕ
  | .leaf _ => 0
  | .ask _ y n => max y.height n.height + 1

def Perfect : Tree k α → ℕ → Prop
  | .leaf _, d => d = 0
  | .ask _ y n, d => ∃ m, d = m + 1 ∧ y.Perfect m ∧ n.Perfect m

/-- Each binary path is realized by an oracle depending only on the round number. -/
def eval : Tree k α → Oracle k → List (Reply k) × α
  | .leaf x, _ => ([], x)
  | .ask q y n, a =>
    let b := a 0 q
    let r := if b then y.eval (fun i p => a (i + 1) p) else n.eval (fun i p => a (i + 1) p)
    ((q, b) :: r.1, r.2)

def truthful (σ : Order k) : Oracle k := fun _ q => q.answer σ

def truthQueries (t : Tree k α) (σ : Order k) : List (Query k) :=
  (t.eval (truthful σ)).1.map Prod.fst

def truthfulOutput (t : Tree k α) (σ : Order k) : α := (t.eval (truthful σ)).2

def paths : Tree k α → List (List (Reply k) × α)
  | .leaf x => [([], x)]
  | .ask q y n => (y.paths.map fun (r, x) => ((q, true) :: r, x)) ++
                   (n.paths.map fun (r, x) => ((q, false) :: r, x))

end Tree

abbrev SortTree (k : ℕ) := Tree k (Order k)
abbrev WinnerTree (k : ℕ) := Tree k (Fin k)

def lies {k : ℕ} (σ : Order k) (r : List (Reply k)) : ℕ :=
  r.countP fun (q, b) => b != q.answer σ

def Noiseless {k : ℕ} (t : SortTree k) : Prop := ∀ σ, t.truthfulOutput σ = σ

def Guarantees {k : ℕ} (t : SortTree k) (e : ℕ) : Prop :=
  ∀ σ a, lies σ (t.eval a).1 ≤ e → (t.eval a).2 = σ

/-- Exact probability of one path, conditional on the true order. -/
def pathProb {k : ℕ} (p : ℚ) (σ : Order k) (r : List (Reply k)) : ℚ :=
  (r.map fun (q, b) => if b == q.answer σ then p else 1 - p).prod

/-- Arithmetic mean over permutations; for ranking use equality, for winner use rank zero. -/
noncomputable def successProb {k : ℕ} {α : Type} (p : ℚ) (correct : Order k → α → Bool)
    (t : Tree k α) : ℚ :=
  (∑ σ : Order k, ((t.paths.map fun (r, x) => if correct σ x then pathProb p σ r else 0).sum)) /
    (Nat.factorial k : ℚ)

end MM33LC
