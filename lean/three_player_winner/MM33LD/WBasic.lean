import MM33LD.Bridge

/-!
# Winner objective: generic tools on the shared model

* `pathProb_eq`: `P(ω | σ) = p^(N - u) q^u` with `u` the number of upsets of `σ` on `ω`.
* `postW p t ω y = Σ_{σ : y best in σ} P(ω | σ)`: (unnormalised) posterior weight of `y` at the
  leaf of `ω`; `successW p t = (1/K!) Σ_ω postW p t ω (guess at ω)`.
* `withGuess t g`: the same games, leaf guess `g ω` on path `ω`.
* `appendGame t G`: play one more game `G ω` after every path `ω`.
-/

namespace NoisyTournament

open Finset

variable {K : ℕ} {α β : Type}

namespace Strategy

/-- replace the leaf guesses by `g ω` -/
def withGuess : {n : ℕ} → Strategy K α n → ((Fin n → Bool) → β) → Strategy K β n
  | _, .leaf _, g => .leaf (g Fin.elim0)
  | _, .game i j h a b, g =>
      .game i j h (withGuess a (fun ω => g (Fin.cons true ω)))
        (withGuess b (fun ω => g (Fin.cons false ω)))

lemma leafGuess_withGuess : ∀ {n : ℕ} (t : Strategy K α n) (g : (Fin n → Bool) → β) ω,
    (t.withGuess g).leafGuess ω = g ω := by
  intro n t
  induction t with
  | leaf a => intro g ω; simp only [withGuess, leafGuess]; congr 1; funext i; exact i.elim0
  | @game n i j h a b iha ihb =>
    intro g ω
    simp only [withGuess, leafGuess, iha, ihb]
    split_ifs with h0
    · rw [← h0]; simp
    · rw [Bool.not_eq_true] at h0; rw [← h0]; simp

lemma upsets_withGuess (σ : Equiv.Perm (Fin K)) : ∀ {n : ℕ} (t : Strategy K α n)
    (g : (Fin n → Bool) → β) ω, (t.withGuess g).upsets σ ω = t.upsets σ ω := by
  intro n t
  induction t with
  | leaf a => intro g ω; rfl
  | @game n i j h a b iha ihb => intro g ω; simp only [withGuess, upsets, iha, ihb]

/-- one more game `G ω = (i, j, i ≠ j)` after every path `ω` (both children keep the old guess) -/
def appendGame : {n : ℕ} → Strategy K α n → ((Fin n → Bool) → {e : Fin K × Fin K // e.1 ≠ e.2}) →
    Strategy K α (n + 1)
  | _, .leaf x, G => .game (G Fin.elim0).1.1 (G Fin.elim0).1.2 (G Fin.elim0).2 (.leaf x) (.leaf x)
  | _, .game i j h a b, G =>
      .game i j h (appendGame a (fun ω => G (Fin.cons true ω)))
        (appendGame b (fun ω => G (Fin.cons false ω)))

end Strategy

section prob

variable {F : Type*} [Field F]

lemma pathProb_withGuess (p : F) (σ : Equiv.Perm (Fin K)) : ∀ {n : ℕ} (t : Strategy K α n)
    (g : (Fin n → Bool) → β) ω, pathProb p σ (t.withGuess g) ω = pathProb p σ t ω := by
  intro n t
  induction t with
  | leaf a => intro g ω; rfl
  | @game n i j h a b iha ihb => intro g ω; simp only [Strategy.withGuess, pathProb, iha, ihb]

/-- `P(ω | σ) = p^(n - u) (1-p)^u`, `u ≤ n` the number of upsets -/
theorem pathProb_eq (p : F) (σ : Equiv.Perm (Fin K)) : ∀ {n : ℕ} (t : Strategy K α n) ω,
    t.upsets σ ω ≤ n ∧ pathProb p σ t ω = p ^ (n - t.upsets σ ω) * (1 - p) ^ (t.upsets σ ω) := by
  intro n t
  induction t with
  | leaf a => intro ω; simp [Strategy.upsets, pathProb]
  | @game n i j h a b iha ihb =>
    intro ω
    by_cases h0 : ω 0 = true
    · obtain ⟨u1, u2⟩ := iha (Fin.tail ω)
      simp only [Strategy.upsets, pathProb, h0, ite_true, winProb]
      split_ifs with hb
      · refine ⟨by omega, ?_⟩; rw [u2, zero_add, show n + 1 - a.upsets σ (Fin.tail ω) =
          (n - a.upsets σ (Fin.tail ω)) + 1 by omega, pow_succ]; ring
      · refine ⟨by omega, ?_⟩; rw [u2, show n + 1 - (1 + a.upsets σ (Fin.tail ω)) =
          n - a.upsets σ (Fin.tail ω) by omega, add_comm 1, pow_succ]; ring
    · obtain ⟨u1, u2⟩ := ihb (Fin.tail ω)
      simp only [Strategy.upsets, pathProb, h0, Bool.false_eq_true, ite_false, winProb]
      split_ifs with hb
      · refine ⟨by omega, ?_⟩; rw [u2, zero_add, show n + 1 - b.upsets σ (Fin.tail ω) =
          (n - b.upsets σ (Fin.tail ω)) + 1 by omega, pow_succ]; ring
      · refine ⟨by omega, ?_⟩; rw [u2, show n + 1 - (1 + b.upsets σ (Fin.tail ω)) =
          n - b.upsets σ (Fin.tail ω) by omega, add_comm 1, pow_succ]; ring

/-- posterior weight (unnormalised) of player `y` at the leaf of `ω` -/
def postW (p : F) {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool) (y : Fin K) : F :=
  ∑ σ : Equiv.Perm (Fin K), if WinnerCorrect y σ then pathProb p σ t ω else 0

lemma successW_eq (p : F) {N : ℕ} (t : Strategy K (Fin K) N) :
    successW p t = ((Nat.factorial K : ℕ) : F)⁻¹ * ∑ ω, postW p t ω (t.leafGuess ω) := by
  simp only [successW, success, postW]
  rw [Finset.sum_comm]

lemma postW_withGuess (p : F) {n : ℕ} (t : Strategy K α n) (g : (Fin n → Bool) → β) ω y :
    postW p (t.withGuess g) ω y = postW p t ω y := by
  simp only [postW, pathProb_withGuess]

lemma successW_withGuess (p : F) {N : ℕ} (t : Strategy K α N) (g : (Fin N → Bool) → Fin K) :
    successW p (t.withGuess g) = ((Nat.factorial K : ℕ) : F)⁻¹ * ∑ ω, postW p t ω (g ω) := by
  rw [successW_eq]; simp only [Strategy.leafGuess_withGuess, postW_withGuess]

/-- value of the leaf of `ω` after one more game `{i, j}` with guesses `gi` (if `i` won) and
`gj` (if `j` won): `Σ_σ P(ω|σ) (P(i beats j|σ) [gi correct] + P(j beats i|σ) [gj correct])` -/
def extVal (p : F) {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool) (i j gi gj : Fin K) : F :=
  ∑ σ : Equiv.Perm (Fin K),
    ((if WinnerCorrect gi σ then pathProb p σ t ω * winProb p σ i j else 0) +
     (if WinnerCorrect gj σ then pathProb p σ t ω * winProb p σ j i else 0))

lemma sum_paths'' {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 1) → Bool) → M) :
    ∑ ω, f ω = ∑ ω, f (Fin.cons true ω) + ∑ ω, f (Fin.cons false ω) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- path sums over a tree with one game appended at every leaf -/
theorem sum_appendGame (p : F) (σ : Equiv.Perm (Fin K)) :
    ∀ {n : ℕ} (t : Strategy K α n) (G : (Fin n → Bool) → {e : Fin K × Fin K // e.1 ≠ e.2})
      (f : (Fin (n + 1) → Bool) → F),
      ∑ ω, f ω * pathProb p σ (t.appendGame G) ω =
        ∑ ω, (f (Fin.snoc ω true) * (pathProb p σ t ω * winProb p σ (G ω).1.1 (G ω).1.2) +
              f (Fin.snoc ω false) * (pathProb p σ t ω * winProb p σ (G ω).1.2 (G ω).1.1)) := by
  intro n t
  induction t with
  | leaf a =>
    intro G f
    rw [sum_paths'']
    simp only [Strategy.appendGame, pathProb, Fin.cons_zero, ite_true, Bool.false_eq_true,
      ite_false, mul_one, one_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    obtain rfl : ω = Fin.elim0 := Subsingleton.elim _ _
    congr 1 <;> congr 1 <;> first | rfl | (congr 1; funext i; fin_cases i; rfl)
  | @game n i j h a b iha ihb =>
    intro G f
    rw [sum_paths'']
    simp only [Strategy.appendGame, pathProb, Fin.cons_zero, ite_true, Bool.false_eq_true,
      ite_false, Fin.tail_cons]
    rw [sum_paths'' (fun ω => f (Fin.snoc ω true) * _ + _)]
    simp only [pathProb, Fin.cons_zero, ite_true, Bool.false_eq_true, ite_false, Fin.tail_cons,
      ← Fin.cons_snoc_eq_snoc_cons]
    have ha := iha (fun ω => G (Fin.cons true ω)) (fun ω => f (Fin.cons true ω))
    have hb := ihb (fun ω => G (Fin.cons false ω)) (fun ω => f (Fin.cons false ω))
    have e1 : ∑ x, f (Fin.cons true x) * (winProb p σ i j *
        pathProb p σ (a.appendGame fun ω => G (Fin.cons true ω)) x) = winProb p σ i j *
        ∑ x, f (Fin.cons true x) * pathProb p σ (a.appendGame fun ω => G (Fin.cons true ω)) x := by
      rw [Finset.mul_sum]; congr 1; funext x; ring
    have e2 : ∑ x, f (Fin.cons false x) * (winProb p σ j i *
        pathProb p σ (b.appendGame fun ω => G (Fin.cons false ω)) x) = winProb p σ j i *
        ∑ x, f (Fin.cons false x) * pathProb p σ (b.appendGame fun ω => G (Fin.cons false ω)) x := by
      rw [Finset.mul_sum]; congr 1; funext x; ring
    rw [e1, e2, ha, hb, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> ring

/-- success of "append one game after every leaf, then guess by `g`" -/
theorem successW_append (p : F) {N : ℕ} (t : Strategy K α N)
    (G : (Fin N → Bool) → {e : Fin K × Fin K // e.1 ≠ e.2}) (g : (Fin (N + 1) → Bool) → Fin K) :
    successW p ((t.appendGame G).withGuess g) = ((Nat.factorial K : ℕ) : F)⁻¹ *
      ∑ ω, extVal p t ω (G ω).1.1 (G ω).1.2 (g (Fin.snoc ω true)) (g (Fin.snoc ω false)) := by
  rw [successW_withGuess]
  congr 1
  simp only [postW, extVal]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have := sum_appendGame p σ t G (fun ω => if WinnerCorrect (g ω) σ then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [this]

end prob

end NoisyTournament
