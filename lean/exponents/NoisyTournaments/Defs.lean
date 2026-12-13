module

public import Mathlib

@[expose] public section

/-!
# Math Magic #33 (optimal noisy tournaments): the model

Shared definitions for all Lean agents (agent LA). Pin: Lean v4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Conventions.
* Players are `Fin K`. A true order is `σ : Equiv.Perm (Fin K)`, read as a ranking:
  `σ i` is the rank of player `i`, rank `0` is the best player, so player `i` is better
  than player `j` in `σ` iff `σ i < σ j`. The true order is uniform over all `K!` orders.
* In every game the better player wins with probability `p` (brief: `1/2 < p < 1`;
  Friedman: `p = 2/3`), independently; `q = 1 - p`. All definitions are stated over an
  arbitrary field `F` (use `F = ℚ` for exact values, `F = ℝ` for analysis).
* A deterministic adaptive strategy of horizon `N` is a decision tree of depth exactly `N`
  (`Strategy K α N`): an internal node `game i j h a b` is a game between distinct players
  `i ≠ j` with children `a` (`i` won) and `b` (`j` won); a leaf carries a guess
  (`α = Equiv.Perm (Fin K)` for ranking (R), `α = Fin K` for winner (W)). The nodes
  `game i j _ a b` and `game j i _ b a` describe the same unordered game `{i, j}` and have the
  same outcome probabilities, so this is the brief's unordered-pair model.
* An outcome path of a depth-`N` tree is `ω : Fin N → Bool`; `ω k = true` iff the
  first-named player of the `k`-th game on the path won.
* `P(path | σ)` (`pathProb`) is the product over the games on the path of `p` if the better
  player in `σ` won and `q` otherwise.
* Success probability (`success`) is `(1/K!) Σ_σ Σ_ω P(ω | σ) [leaf guess of ω correct for σ]`.
* `IsOptimal correct p N v`: every horizon-`N` strategy has success at most `v`, and some
  strategy attains `v` (the optimum over the finite set of strategies equals `v`).
* Liar sorting: `LiarSorts e t` iff the leaf guess equals `σ` for every `σ` and every path
  with at most `e` games won by the worse player in `σ`; `liarNumber K e` is the least such
  horizon, `sortingNumber K = liarNumber K 0` is the least worst-case depth of a noiseless
  comparison sorting tree (a depth-`≤ N` sorting tree pads to depth exactly `N`).
-/

namespace NoisyTournament

open Finset

/-- Deterministic adaptive strategy of horizon exactly `n` with guesses in `α`, for players
`Fin K`. `game i j h a b`: play `i` against `j` (`h : i ≠ j`); continue with `a` if `i` won,
with `b` if `j` won. -/
inductive Strategy (K : ℕ) (α : Type) : ℕ → Type where
  | leaf (guess : α) : Strategy K α 0
  | game {n : ℕ} (i j : Fin K) (hij : i ≠ j) (iWins jWins : Strategy K α n) :
      Strategy K α (n + 1)

variable {K : ℕ} {α : Type}

/-- `i` is better than `j` in the true order `σ` (`σ` maps a player to its rank, 0 = best). -/
def Better (σ : Equiv.Perm (Fin K)) (i j : Fin K) : Prop := σ i < σ j

instance (σ : Equiv.Perm (Fin K)) (i j : Fin K) : Decidable (Better σ i j) :=
  inferInstanceAs (Decidable (σ i < σ j))

namespace Strategy

/-- The guess at the leaf reached by outcome path `ω`. -/
def leafGuess : {n : ℕ} → Strategy K α n → (Fin n → Bool) → α
  | _, leaf g, _ => g
  | _, game _ _ _ a b, ω =>
      if ω 0 then leafGuess a (Fin.tail ω) else leafGuess b (Fin.tail ω)

/-- Number of games on path `ω` won by the worse player in `σ` (upsets). -/
def upsets (σ : Equiv.Perm (Fin K)) : {n : ℕ} → Strategy K α n → (Fin n → Bool) → ℕ
  | _, leaf _, _ => 0
  | _, game i j _ a b, ω =>
      if ω 0 then (if Better σ i j then 0 else 1) + upsets σ a (Fin.tail ω)
      else (if Better σ j i then 0 else 1) + upsets σ b (Fin.tail ω)

end Strategy

section Probability

variable {F : Type*} [Field F]

/-- Probability that player `w` beats player `l` in one game, true order `σ`. -/
def winProb (p : F) (σ : Equiv.Perm (Fin K)) (w l : Fin K) : F :=
  if Better σ w l then p else 1 - p

/-- `P(path ω | σ)`: product over the games on the path of `p` if the better player won,
`q = 1 - p` otherwise. -/
def pathProb (p : F) (σ : Equiv.Perm (Fin K)) :
    {n : ℕ} → Strategy K α n → (Fin n → Bool) → F
  | _, .leaf _, _ => 1
  | _, .game i j _ a b, ω =>
      if ω 0 then winProb p σ i j * pathProb p σ a (Fin.tail ω)
      else winProb p σ j i * pathProb p σ b (Fin.tail ω)

/-- Success probability of strategy `t` when a leaf guess `g` is correct for the true order
`σ` iff `correct g σ`: `(1/K!) Σ_σ Σ_ω P(ω | σ) [correct (leaf guess of ω) σ]`. -/
def success (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
    (p : F) {N : ℕ} (t : Strategy K α N) : F :=
  ((Nat.factorial K : ℕ) : F)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
    if correct (t.leafGuess ω) σ then pathProb p σ t ω else 0

end Probability

/-- Ranking (R): the guess `τ` is correct iff it is the true order. -/
def RankCorrect (τ σ : Equiv.Perm (Fin K)) : Prop := τ = σ

/-- Winner (W): the guess `x` is correct iff `x` is the best player (rank 0). -/
def WinnerCorrect (x : Fin K) (σ : Equiv.Perm (Fin K)) : Prop := ((σ x : Fin K) : ℕ) = 0

instance (τ σ : Equiv.Perm (Fin K)) : Decidable (RankCorrect τ σ) :=
  inferInstanceAs (Decidable (τ = σ))

instance (x : Fin K) (σ : Equiv.Perm (Fin K)) : Decidable (WinnerCorrect x σ) :=
  inferInstanceAs (Decidable (((σ x : Fin K) : ℕ) = 0))

section Optimum

variable {F : Type*} [Field F]

/-- Success probability for ranking (R). -/
def successR (p : F) {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) : F :=
  success RankCorrect p t

/-- Success probability for winner (W). -/
def successW (p : F) {N : ℕ} (t : Strategy K (Fin K) N) : F :=
  success WinnerCorrect p t

variable [LinearOrder F]

/-- `v` is the optimum over all horizon-`N` strategies: an upper bound attained by some
strategy. -/
def IsOptimal (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
    (p : F) (N : ℕ) (v : F) : Prop :=
  (∀ t : Strategy K α N, success correct p t ≤ v) ∧ ∃ t : Strategy K α N, success correct p t = v

/-- Optimal ranking success probability for `K` players and horizon `N` equals `v`. -/
def IsOptimalR (p : F) (K N : ℕ) (v : F) : Prop :=
  IsOptimal (α := Equiv.Perm (Fin K)) (RankCorrect (K := K)) p N v

/-- Optimal winner success probability for `K` players and horizon `N` equals `v`. -/
def IsOptimalW (p : F) (K N : ℕ) (v : F) : Prop :=
  IsOptimal (α := Fin K) (WinnerCorrect (K := K)) p N v

end Optimum

section Liar

/-- `t` sorts with at most `e` lies: its leaf guess is the true order on every path with at
most `e` games won by the worse player. -/
def LiarSorts (e : ℕ) {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin K)) (ω : Fin N → Bool), t.upsets σ ω ≤ e → t.leafGuess ω = σ

/-- Some horizon-`N` strategy sorts `K` players with at most `e` lies. -/
def LiarSortable (K e N : ℕ) : Prop :=
  ∃ t : Strategy K (Equiv.Perm (Fin K)) N, LiarSorts e t

/-- `N_K(e)`: least horizon of a strategy sorting `K` players with at most `e` lies. -/
noncomputable def liarNumber (K e : ℕ) : ℕ := sInf {N | LiarSortable K e N}

/-- `S(K)`: least worst-case depth of a noiseless comparison sorting tree, `= N_K(0)`. -/
noncomputable def sortingNumber (K : ℕ) : ℕ := liarNumber K 0

end Liar

end NoisyTournament
