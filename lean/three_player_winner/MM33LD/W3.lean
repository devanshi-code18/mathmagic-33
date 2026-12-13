import MM33LD.WBasic

/-!
# K = 3 winner: for `p ≥ 2/3` the optimal final guess does not depend on `p` (T2 Theorem 8(a))

At the leaf of a path `ω`, player `y`'s posterior weight is
`postW y = P(ω | σ₁) + P(ω | σ₂)` over the two orders with `y` on top, `= p^(N-u₁) q^(u₁) +
p^(N-u₂) q^(u₂)` with `u₁, u₂` their upset counts. For `p ≥ 2/3` (i.e. `p/q ≥ 2`):
`postW y > postW z` iff `(min u, max u)` of `y` is lexicographically smaller than that of `z`.
So the posterior-optimal guess is the player whose best order has the fewest upsets, ties broken
by its other order — the same rule for every `p ∈ [2/3, 1)`.
-/

namespace MM33K3

open Finset NoisyTournament

/-- the two orders with player `y` on top -/
def top1 : Fin 3 → Ord3
  | 0 => o1
  | 1 => o3
  | 2 => r1

def top2 : Fin 3 → Ord3
  | 0 => o2
  | 1 => r2
  | 2 => r3

lemma winner_orders : ∀ (y : Fin 3) (σ : Ord3), WinnerCorrect y σ ↔ (σ = top1 y ∨ σ = top2 y) := by
  decide

lemma top12_ne : ∀ y : Fin 3, top1 y ≠ top2 y := by decide

variable {F : Type*} [Field F]

lemma postW_eq (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (y : Fin 3) :
    postW p t ω y = pathProb p (top1 y) t ω + pathProb p (top2 y) t ω := by
  unfold postW
  rw [Finset.sum_eq_add_of_mem (top1 y) (top2 y) (mem_univ _) (mem_univ _) (top12_ne y)]
  · simp [(winner_orders y (top1 y)).2 (Or.inl rfl), (winner_orders y (top2 y)).2 (Or.inr rfl)]
  · intro c _ hc
    have : ¬ WinnerCorrect y c := by rw [winner_orders]; tauto
    simp [this]

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- `f u = p^(N-u) q^u` halves (at least) with every extra upset when `p ≥ 2q` -/
lemma two_mul_le (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) (N u v : ℕ) (huv : u < v) (hv : v ≤ N) :
    2 * (p ^ (N - v) * (1 - p) ^ v) ≤ p ^ (N - u) * (1 - p) ^ u := by
  have hq : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  have h2 : 2 * (1 - p) ≤ p := by linarith
  set k := v - u with hk
  have hk1 : 1 ≤ k := by omega
  have e : (1 - p) ^ k * (p ^ (N - u) * (1 - p) ^ u) = p ^ k * (p ^ (N - v) * (1 - p) ^ v) := by
    rw [show N - u = (N - v) + k by omega, show v = u + k by omega, pow_add, pow_add]; ring
  have hpk : 2 * (1 - p) ^ k ≤ p ^ k := by
    calc 2 * (1 - p) ^ k ≤ 2 ^ k * (1 - p) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le _)
          calc (2 : F) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
      _ = (2 * (1 - p)) ^ k := by rw [mul_pow]
      _ ≤ p ^ k := pow_le_pow_left₀ (by linarith) h2 k
  have hpos : 0 < (1 - p) ^ k := pow_pos hq k
  have hf : 0 ≤ p ^ (N - v) * (1 - p) ^ v := mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq.le _)
  by_contra hcon
  push_neg at hcon
  have : (1 - p) ^ k * (p ^ (N - u) * (1 - p) ^ u) < (1 - p) ^ k * (2 * (p ^ (N - v) * (1 - p) ^ v)) :=
    mul_lt_mul_of_pos_left hcon hpos
  rw [e] at this
  nlinarith

lemma f_pos (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) (N u : ℕ) : 0 < p ^ (N - u) * (1 - p) ^ u :=
  mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

lemma f_anti (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) (N u v : ℕ) (huv : u ≤ v) (hv : v ≤ N) :
    p ^ (N - v) * (1 - p) ^ v ≤ p ^ (N - u) * (1 - p) ^ u := by
  rcases eq_or_lt_of_le huv with rfl | h
  · exact le_rfl
  · have := two_mul_le p hp hp1 N u v h hv
    have := f_pos p hp hp1 N v
    linarith

/-- lexicographic order on `(fewest upsets, other order's upsets)` -/
def lexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance (a b : ℕ × ℕ) : Decidable (lexLt a b) := by unfold lexLt; infer_instance

/-- the core comparison: for `p ≥ 2/3`, `f u₁ + f u₂ > f v₁ + f v₂` iff `(u₁,u₂) <lex (v₁,v₂)`
(`u₁ ≤ u₂ ≤ N`, `v₁ ≤ v₂ ≤ N`, `f u = p^(N-u) q^u`) -/
theorem sum2_lt_iff (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) (N u1 u2 v1 v2 : ℕ) (hu : u1 ≤ u2)
    (hv : v1 ≤ v2) (hu2 : u2 ≤ N) (hv2 : v2 ≤ N) :
    p ^ (N - v1) * (1 - p) ^ v1 + p ^ (N - v2) * (1 - p) ^ v2 <
      p ^ (N - u1) * (1 - p) ^ u1 + p ^ (N - u2) * (1 - p) ^ u2 ↔ lexLt (u1, u2) (v1, v2) := by
  have key : ∀ a1 a2 b1 b2 : ℕ, a1 ≤ a2 → b1 ≤ b2 → a2 ≤ N → b2 ≤ N → lexLt (a1, a2) (b1, b2) →
      p ^ (N - b1) * (1 - p) ^ b1 + p ^ (N - b2) * (1 - p) ^ b2 <
        p ^ (N - a1) * (1 - p) ^ a1 + p ^ (N - a2) * (1 - p) ^ a2 := by
    intro a1 a2 b1 b2 ha hb ha2 hb2 hlt
    rcases hlt with h | ⟨h1, h2⟩
    · simp only at h
      have := two_mul_le p hp hp1 N a1 b1 h (by omega)
      have := f_anti p hp hp1 N b1 b2 hb hb2
      have := f_pos p hp hp1 N a2
      linarith
    · simp only at h1 h2
      subst h1
      have h3 := two_mul_le p hp hp1 N a2 b2 h2 hb2
      have := f_pos p hp hp1 N b2
      linarith
  constructor
  · intro h
    by_contra hn
    unfold lexLt at hn
    simp only [not_or, not_and, not_lt] at hn
    rcases lt_or_eq_of_le hn.1 with h1 | h1
    · have := key v1 v2 u1 u2 hv hu hv2 hu2 (Or.inl h1); linarith
    · rcases lt_or_eq_of_le (hn.2 h1.symm) with h2 | h2
      · have := key v1 v2 u1 u2 hv hu hv2 hu2 (Or.inr ⟨h1, h2⟩); linarith
      · subst h1; subst h2; linarith
  · exact key u1 u2 v1 v2 hu hv hu2 hv2

/-- the upset key of player `y` at the leaf of `ω`: (fewest, other) upsets of its two orders -/
def keyU {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (y : Fin 3) : ℕ × ℕ :=
  (min (t.upsets (top1 y) ω) (t.upsets (top2 y) ω), max (t.upsets (top1 y) ω) (t.upsets (top2 y) ω))

/-- **Theorem 8(a) (K = 3 winner).** For every `p ∈ [2/3, 1)`, every strategy, every path and
all players `y, z`: `y` has larger posterior weight than `z` iff the upset key of `y` is
lexicographically smaller. -/
theorem w3_postW_lt_iff (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {α : Type} {N : ℕ}
    (t : Strategy 3 α N) (ω : Fin N → Bool) (y z : Fin 3) :
    postW p t ω z < postW p t ω y ↔ lexLt (keyU t ω y) (keyU t ω z) := by
  rw [postW_eq, postW_eq]
  obtain ⟨b1, e1⟩ := pathProb_eq p (top1 y) t ω
  obtain ⟨b2, e2⟩ := pathProb_eq p (top2 y) t ω
  obtain ⟨b3, e3⟩ := pathProb_eq p (top1 z) t ω
  obtain ⟨b4, e4⟩ := pathProb_eq p (top2 z) t ω
  rw [e1, e2, e3, e4]
  unfold keyU
  set u1 := t.upsets (top1 y) ω
  set u2 := t.upsets (top2 y) ω
  set v1 := t.upsets (top1 z) ω
  set v2 := t.upsets (top2 z) ω
  have hy : p ^ (N - u1) * (1 - p) ^ u1 + p ^ (N - u2) * (1 - p) ^ u2 =
      p ^ (N - min u1 u2) * (1 - p) ^ (min u1 u2) + p ^ (N - max u1 u2) * (1 - p) ^ (max u1 u2) := by
    rcases le_total u1 u2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hz : p ^ (N - v1) * (1 - p) ^ v1 + p ^ (N - v2) * (1 - p) ^ v2 =
      p ^ (N - min v1 v2) * (1 - p) ^ (min v1 v2) + p ^ (N - max v1 v2) * (1 - p) ^ (max v1 v2) := by
    rcases le_total v1 v2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  rw [hy, hz]
  exact sum2_lt_iff p hp hp1 N _ _ _ _ (min_le_max) (min_le_max) (max_le b1 b2) (max_le b3 b4)

/-- lexicographically best of three keys (first in the order `A, B, C`) -/
def best3 (k : Fin 3 → ℕ × ℕ) : Fin 3 :=
  if ¬ lexLt (k 1) (k 0) ∧ ¬ lexLt (k 2) (k 0) then 0 else if ¬ lexLt (k 2) (k 1) then 1 else 2

lemma best3_spec (k : Fin 3 → ℕ × ℕ) (z : Fin 3) : ¬ lexLt (k z) (k (best3 k)) := by
  unfold best3 lexLt
  split_ifs with h1 h2 <;> simp only [lexLt, not_and, not_or, not_lt] at * <;> fin_cases z <;>
    simp <;> omega

/-- the lexicographic guess rule (depends only on upset counts, not on `p`) -/
def lexGuess {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) : Fin 3 := best3 (keyU t ω)

theorem postW_lexGuess (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {α : Type} {N : ℕ}
    (t : Strategy 3 α N) (ω : Fin N → Bool) (z : Fin 3) : postW p t ω z ≤ postW p t ω (lexGuess t ω) := by
  by_contra h
  push_neg at h
  exact best3_spec (keyU t ω) z ((w3_postW_lt_iff p hp hp1 t ω z (lexGuess t ω)).1 h)

/-- **Theorem 8(a), strategy form.** For every `p ∈ [2/3, 1)` and every horizon-`N` winner
strategy `t`, replacing its leaf guesses by the (p-independent) lexicographic rule does not lower
the success probability. Hence some optimal strategy uses the lexicographic guess, for every
`p ≥ 2/3`. -/
theorem w3_lexGuess_better (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {N : ℕ}
    (t : Strategy 3 (Fin 3) N) : successW p t ≤ successW p (t.withGuess (lexGuess t)) := by
  rw [successW_eq, successW_withGuess]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun ω _ => postW_lexGuess p hp hp1 t ω _)

theorem w3_lexGuess_optimal (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {N : ℕ} (v : F)
    (hv : IsOptimalW p 3 N v) : ∃ t : Strategy 3 (Fin 3) N,
      successW p (t.withGuess (lexGuess t)) = v := by
  obtain ⟨hle, t, ht⟩ := hv
  exact ⟨t, le_antisymm (hle _) (ht ▸ w3_lexGuess_better p hp hp1 t)⟩

end MM33K3
