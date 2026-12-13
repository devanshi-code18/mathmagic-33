import MM33LD.W2

/-!
# K = 3 winner: "A has beaten B k times" with one game left (T2 Theorem 4)

After `k ≥ 1` games in which `A` beat `B` every time (and nothing else), with one game left:
every game is optimal iff `p (p^k + q^k) ≤ 2 q p^k` (i.e. `x^k - 2x^(k-1) + 1 ≤ 0`, `x = p/q`);
otherwise `A–C` is the unique optimal game. For `k = 3` the condition is `p² + p - 1 ≤ 0`, i.e.
`p ≤ (√5 - 1)/2` (golden ratio threshold `x = φ`).
-/

namespace MM33K3

open Finset NoisyTournament

/-- `k` games, all `A–B` (leaf guess `A`) -/
def allAB : (k : ℕ) → Strategy 3 (Fin 3) k
  | 0 => .leaf 0
  | k + 1 => .game 0 1 (by decide) (allAB k) (allAB k)

lemma upsets_allAB (σ : Ord3) : ∀ k : ℕ,
    (allAB k).upsets σ (fun _ => true) = if Better σ 0 1 then 0 else k := by
  intro k
  induction k with
  | zero => simp [allAB, Strategy.upsets]
  | succ k ih =>
    simp only [allAB, Strategy.upsets, ite_true]
    rw [show (Fin.tail (fun _ : Fin (k + 1) => true) : Fin k → Bool) = fun _ => true from rfl, ih]
    split_ifs <;> omega

lemma better_vals : Better o1 0 1 ∧ Better o2 0 1 ∧ ¬ Better o3 0 1 ∧ ¬ Better r1 0 1 ∧
    ¬ Better r2 0 1 ∧ Better r3 0 1 := by decide

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma postW_allAB (p : F) (k : ℕ) :
    postW p (allAB k) (fun _ => true) 0 = 2 * p ^ k ∧
    postW p (allAB k) (fun _ => true) 1 = 2 * (1 - p) ^ k ∧
    postW p (allAB k) (fun _ => true) 2 = p ^ k + (1 - p) ^ k := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := better_vals
  refine ⟨?_, ?_, ?_⟩ <;> rw [postW_fW] <;>
    simp only [top1, top2, upsets_allAB, b1, b2, b3, b4, b5, b6, ite_true, ite_false, fW,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, one_mul] <;> ring

/-- **Theorem 4 (K = 3 winner).** After `A` beat `B` in all of the first `k ≥ 1` games, with one game
left: if `p (p^k + q^k) ≤ 2 q p^k` every game is optimal; otherwise exactly the game `A–C`. -/
theorem w3_thm4 (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (k : ℕ) (hk : 1 ≤ k) (i j : Fin 3)
    (h : i ≠ j) :
    (p * (p ^ k + (1 - p) ^ k) ≤ 2 * (1 - p) * p ^ k → IsOptGame p (allAB k) (fun _ => true) i j) ∧
    (2 * (1 - p) * p ^ k < p * (p ^ k + (1 - p) ^ k) →
      (IsOptGame p (allAB k) (fun _ => true) i j ↔ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) := by
  obtain ⟨wA, wB, wC⟩ := postW_allAB p k
  have hq : 0 < 1 - p := by linarith
  have hlt : (1 - p) ^ k < p ^ k := pow_lt_pow_left₀ (by linarith) hq.le (by omega)
  have hqk : 0 < (1 - p) ^ k := pow_pos hq k
  have hWmax : Wmax p (allAB k) (fun _ => true) = 2 * p ^ k := by
    unfold Wmax; rw [wA, wB, wC]
    have h1 : 2 * (1 - p) ^ k ≤ 2 * p ^ k := by linarith
    have h2 : p ^ k + (1 - p) ^ k ≤ 2 * p ^ k := by linarith
    rw [max_eq_left h1, max_eq_left h2]
  have hM2 : M2 p (allAB k) (fun _ => true) = 2 * p ^ k + (p ^ k + (1 - p) ^ k) := by
    unfold M2; rw [wA, wB, wC]
    have h1 : 2 * p ^ k + 2 * (1 - p) ^ k ≤ 2 * p ^ k + (p ^ k + (1 - p) ^ k) := by linarith
    have h2 : 2 * (1 - p) ^ k + (p ^ k + (1 - p) ^ k) ≤ 2 * p ^ k + (p ^ k + (1 - p) ^ k) := by
      linarith
    rw [max_eq_right h1, max_eq_left h2]
  rw [w3_oneGame p hp hp1 _ _ i j h, hWmax, hM2]
  constructor
  · intro hc; left; nlinarith
  · intro hc
    have hnot : ¬ (p * (2 * p ^ k + (p ^ k + (1 - p) ^ k)) ≤ 2 * p ^ k) := by
      intro h'; nlinarith
    simp only [hnot, false_or]
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at h <;>
      simp [wA, wB, wC] <;> first | (intro h'; nlinarith) | ring | (intro h'; linarith)

/-- `k = 3`: every game is optimal iff `p² + p - 1 ≤ 0` (`p ≤ (√5-1)/2`), otherwise only `A–C`. -/
theorem w3_thm4_k3 (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) :
    p * (p ^ 3 + (1 - p) ^ 3) ≤ 2 * (1 - p) * p ^ 3 ↔ p ^ 2 + p - 1 ≤ 0 := by
  have e : 2 * (1 - p) * p ^ 3 - p * (p ^ 3 + (1 - p) ^ 3) = - p * ((2 * p - 1) * (p ^ 2 + p - 1)) := by
    ring
  constructor
  · intro h
    by_contra hc; push_neg at hc
    have : 0 < p * ((2 * p - 1) * (p ^ 2 + p - 1)) :=
      mul_pos (by linarith) (mul_pos (by linarith) hc)
    nlinarith
  · intro h
    have : 0 ≤ - p * ((2 * p - 1) * (p ^ 2 + p - 1)) := by
      have h1 : (2 * p - 1) * (p ^ 2 + p - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      nlinarith
    linarith

end MM33K3
