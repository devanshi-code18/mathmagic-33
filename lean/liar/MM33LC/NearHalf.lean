import NoisyTournaments.VolumeBound

/-!
# Q4, Theorem B: p near 1/2, first-order expansion of the success probability

Shared model (LA's `NoisyTournaments/Defs.lean`). Write `ε = 2p - 1`. For any objective `correct` and
any horizon-`N` strategy `t`,

  `success correct p t = c0 t + ε · c1 t + R`, `|R| ≤ 4^N ε²`  (`0 ≤ ε ≤ 1`),

with `c0 t = (K!)⁻¹ 2^(-N) · #{(σ, ω) correct}` and
`c1 t = (K!)⁻¹ 2^(-N) · Σ_{(σ, ω) correct} (N - 2·upsets(σ, ω))` (`success_first_order`).
For ranking every path has exactly one correct order, so `c0 = 1/K!` (`c0_rank`); for the winner
objective `c0 = 1/K` (`c0_winner`). Hence near `p = 1/2` every optimal strategy maximizes the first-order
coefficient `c1` (`success_lt_of_c1_lt`). For the Bayes guess `c1` is
`(1/K!) E[max_s S_s]` (ranking) and `(1/K) E[max_x net_x]` (winner), the interpretation in the notes.
-/

namespace NoisyTournament.Q4

open Finset

variable {K : ℕ} {α : Type}

section Expansion

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `|(1+ε)^a (1-ε)^b - (1 + (a-b)ε)| ≤ 4^(a+b) ε²` for `0 ≤ ε ≤ 1`. -/
theorem pow_first_order {ε : F} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ∀ a b : ℕ,
    |(1 + ε) ^ a * (1 - ε) ^ b - (1 + ((a : F) - b) * ε)| ≤ 4 ^ (a + b) * ε ^ 2 := by
  intro a b
  induction a with
  | zero =>
    induction b with
    | zero => simp; positivity
    | succ b ih =>
      have key : (1 + ε) ^ 0 * (1 - ε) ^ (b + 1) - (1 + (((0 : ℕ) : F) - ((b + 1 : ℕ) : F)) * ε) =
          (1 - ε) * ((1 + ε) ^ 0 * (1 - ε) ^ b - (1 + (((0 : ℕ) : F) - (b : F)) * ε)) +
            (b : F) * ε ^ 2 := by push_cast; ring
      rw [key]
      have hb : (b : F) ≤ 4 ^ (0 + b) := by
        have : (b : ℕ) < 4 ^ b := Nat.lt_pow_self (by norm_num)
        rw [zero_add]; exact_mod_cast this.le
      calc |(1 - ε) * ((1 + ε) ^ 0 * (1 - ε) ^ b - (1 + (((0 : ℕ) : F) - (b : F)) * ε)) +
            (b : F) * ε ^ 2|
          ≤ |1 - ε| * |(1 + ε) ^ 0 * (1 - ε) ^ b - (1 + (((0 : ℕ) : F) - (b : F)) * ε)| +
            (b : F) * ε ^ 2 := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg b) (sq_nonneg ε))]
        _ ≤ 1 * (4 ^ (0 + b) * ε ^ 2) + 4 ^ (0 + b) * ε ^ 2 := by
            have hq : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
            have := mul_le_mul hq ih (abs_nonneg _) (by norm_num)
            have hbe : (b : F) * ε ^ 2 ≤ 4 ^ (0 + b) * ε ^ 2 :=
              mul_le_mul_of_nonneg_right hb (sq_nonneg ε)
            linarith
        _ ≤ 4 ^ (0 + (b + 1)) * ε ^ 2 := by
            have h4 : (4 : F) ^ (0 + (b + 1)) = 4 ^ (0 + b) * 4 := by
              rw [show 0 + (b + 1) = (0 + b) + 1 by omega, pow_succ]
            rw [h4]
            nlinarith [mul_nonneg (pow_nonneg (show (0 : F) ≤ 4 by norm_num) (0 + b)) (sq_nonneg ε)]
  | succ a ih =>
    have key : (1 + ε) ^ (a + 1) * (1 - ε) ^ b - (1 + (((a + 1 : ℕ) : F) - b) * ε) =
        (1 + ε) * ((1 + ε) ^ a * (1 - ε) ^ b - (1 + ((a : F) - b) * ε)) +
          ((a : F) - b) * ε ^ 2 := by push_cast; ring
    rw [key]
    have hab : |(a : F) - b| ≤ 4 ^ (a + b) := by
      have h1 : |(a : F) - b| ≤ (a : F) + b := by
        rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg a : (0 : F) ≤ a),
          (Nat.cast_nonneg b : (0 : F) ≤ b)]
      have h2 : (a + b : ℕ) < 4 ^ (a + b) := Nat.lt_pow_self (by norm_num)
      have h3 : ((a + b : ℕ) : F) ≤ 4 ^ (a + b) := by exact_mod_cast h2.le
      push_cast at h3
      linarith
    calc |(1 + ε) * ((1 + ε) ^ a * (1 - ε) ^ b - (1 + ((a : F) - b) * ε)) + ((a : F) - b) * ε ^ 2|
        ≤ |1 + ε| * |(1 + ε) ^ a * (1 - ε) ^ b - (1 + ((a : F) - b) * ε)| +
            |(a : F) - b| * ε ^ 2 := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      _ ≤ 2 * (4 ^ (a + b) * ε ^ 2) + 4 ^ (a + b) * ε ^ 2 := by
          have hq : |1 + ε| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
          have := mul_le_mul hq ih (abs_nonneg _) (by norm_num)
          have hbe : |(a : F) - b| * ε ^ 2 ≤ 4 ^ (a + b) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hab (sq_nonneg ε)
          linarith
      _ ≤ 4 ^ (a + 1 + b) * ε ^ 2 := by
          have h4 : (4 : F) ^ (a + 1 + b) = 4 ^ (a + b) * 4 := by
            rw [show a + 1 + b = (a + b) + 1 by omega, pow_succ]
          rw [h4]
          nlinarith [mul_nonneg (pow_nonneg (show (0 : F) ≤ 4 by norm_num) (a + b)) (sq_nonneg ε)]

/-- Path probability to first order: `|pathProb - 2^(-N)(1 + (N - 2u) ε)| ≤ 2^N ε²`, `p = (1+ε)/2`. -/
theorem pathProb_first_order {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) (σ : Equiv.Perm (Fin K))
    {N : ℕ} (t : Strategy K α N) (ω : Fin N → Bool) :
    |pathProb p σ t ω - (2 ^ N)⁻¹ * (1 + ((N : F) - 2 * (t.upsets σ ω : F)) * (2 * p - 1))| ≤
      2 ^ N * (2 * p - 1) ^ 2 := by
  set u := t.upsets σ ω with hu
  have huN : u ≤ N := upsets_le σ t ω
  set ε : F := 2 * p - 1 with hε
  have h0 : 0 ≤ ε := by rw [hε]; linarith
  have h1 : ε ≤ 1 := by rw [hε]; linarith
  have hp : p = (1 + ε) / 2 := by rw [hε]; ring
  have hq : 1 - p = (1 - ε) / 2 := by rw [hε]; ring
  have hpp : pathProb p σ t ω = (2 ^ N)⁻¹ * ((1 + ε) ^ (N - u) * (1 - ε) ^ u) := by
    rw [pathProb_eq, ← hu, hq, hp, div_pow, div_pow, div_mul_div_comm, ← pow_add,
      show N - u + u = N by omega, div_eq_inv_mul]
  have hlin : ((N : F) - 2 * (u : F)) = (((N - u : ℕ) : F) - (u : F)) := by
    rw [Nat.cast_sub huN]; ring
  rw [hpp, hlin, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hb := pow_first_order h0 h1 (N - u) u
  rw [show N - u + u = N by omega] at hb
  calc (2 ^ N : F)⁻¹ * |(1 + ε) ^ (N - u) * (1 - ε) ^ u - (1 + (((N - u : ℕ) : F) - (u : F)) * ε)|
      ≤ (2 ^ N : F)⁻¹ * (4 ^ N * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))
    _ = 2 ^ N * ε ^ 2 := by
        rw [show (4 : F) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num]
        field_simp

end Expansion

section Success

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]

/-- Zeroth-order coefficient: `(K!)⁻¹ 2^(-N) · #{(σ, ω) correct}`. -/
noncomputable def c0 {N : ℕ} (t : Strategy K α N) : F :=
  ((K.factorial : ℕ) : F)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
    if correct (t.leafGuess ω) σ then (2 ^ N : F)⁻¹ else 0

/-- First-order coefficient: `(K!)⁻¹ 2^(-N) · Σ_{(σ, ω) correct} (N - 2·upsets)`. -/
noncomputable def c1 {N : ℕ} (t : Strategy K α N) : F :=
  ((K.factorial : ℕ) : F)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
    if correct (t.leafGuess ω) σ then (2 ^ N : F)⁻¹ * ((N : F) - 2 * (t.upsets σ ω : F)) else 0

/-- **Theorem B (first-order expansion at p = 1/2).** For `1/2 ≤ p ≤ 1`,
`|success p t - c0 t - (2p-1) c1 t| ≤ 4^N (2p-1)²`. -/
theorem success_first_order {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N : ℕ}
    (t : Strategy K α N) :
    |success correct p t - c0 correct t - (2 * p - 1) * c1 correct t| ≤ 4 ^ N * (2 * p - 1) ^ 2 := by
  have hK : (0 : F) < ((K.factorial : ℕ) : F) := by exact_mod_cast Nat.factorial_pos K
  have hdiff : success correct p t - c0 correct t - (2 * p - 1) * c1 correct t =
      ((K.factorial : ℕ) : F)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
        (if correct (t.leafGuess ω) σ then
          pathProb p σ t ω - (2 ^ N)⁻¹ * (1 + ((N : F) - 2 * (t.upsets σ ω : F)) * (2 * p - 1))
        else 0) := by
    have e1 : success correct p t - c0 correct t - (2 * p - 1) * c1 correct t =
        ((K.factorial : ℕ) : F)⁻¹ * (
          (∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
            if correct (t.leafGuess ω) σ then pathProb p σ t ω else 0) -
          (∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
            if correct (t.leafGuess ω) σ then (2 ^ N : F)⁻¹ else 0) -
          (2 * p - 1) * (∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
            if correct (t.leafGuess ω) σ then
              (2 ^ N : F)⁻¹ * ((N : F) - 2 * (t.upsets σ ω : F)) else 0)) := by
      unfold success c0 c1; ring
    rw [e1]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    split_ifs <;> ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hK)]
  have hterm : ∀ σ ω, |(if correct (t.leafGuess ω) σ then
      pathProb p σ t ω - (2 ^ N)⁻¹ * (1 + ((N : F) - 2 * (t.upsets σ ω : F)) * (2 * p - 1))
      else 0)| ≤ 2 ^ N * (2 * p - 1) ^ 2 := by
    intro σ ω
    split_ifs
    · exact pathProb_first_order hp1 hp2 σ t ω
    · simp only [abs_zero]; positivity
  calc ((K.factorial : ℕ) : F)⁻¹ * |∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
        (if correct (t.leafGuess ω) σ then
          pathProb p σ t ω - (2 ^ N)⁻¹ * (1 + ((N : F) - 2 * (t.upsets σ ω : F)) * (2 * p - 1))
        else 0)|
      ≤ ((K.factorial : ℕ) : F)⁻¹ * ∑ _σ : Equiv.Perm (Fin K), ∑ _ω : Fin N → Bool,
          2 ^ N * (2 * p - 1) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK.le)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun σ _ => ?_))
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun ω _ => hterm σ ω))
    _ = 4 ^ N * (2 * p - 1) ^ 2 := by
        simp only [Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_bool, nsmul_eq_mul]
        rw [show (4 : F) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num]
        push_cast
        field_simp

/-- **Theorem B, consequence.** Two strategies with the same zeroth-order coefficient: if
`c1 t < c1 t'` then `t` is strictly worse than `t'` for every `p` with
`0 < 2p - 1 < (c1 t' - c1 t) / (2·4^N)`. -/
theorem success_lt_of_c1_lt {p : F} (hp1 : 1 / 2 < p) (hp2 : p ≤ 1) {N : ℕ}
    (t t' : Strategy K α N) (h0 : c0 (F := F) correct t = c0 (F := F) correct t')
    (hsmall : 2 * (4 : F) ^ N * (2 * p - 1) < c1 correct t' - c1 correct t) :
    success correct p t < success correct p t' := by
  have hb := success_first_order correct hp1.le hp2 t
  have hb' := success_first_order correct hp1.le hp2 t'
  have he : 0 < 2 * p - 1 := by linarith
  rw [abs_le] at hb hb'
  nlinarith [hb.1, hb.2, hb'.1, hb'.2, mul_lt_mul_of_pos_left hsmall he]

end Success

/-- Ranking: every path has exactly one correct order, so `c0 = 1/K!` for every strategy. -/
theorem c0_rank {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {N : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) N) :
    c0 (F := F) (RankCorrect (K := K)) t = ((K.factorial : ℕ) : F)⁻¹ := by
  unfold c0
  rw [Finset.sum_comm]
  have : ∀ ω : Fin N → Bool, (∑ σ : Equiv.Perm (Fin K),
      if RankCorrect (t.leafGuess ω) σ then (2 ^ N : F)⁻¹ else 0) = (2 ^ N : F)⁻¹ := by
    intro ω
    rw [Finset.sum_eq_single (t.leafGuess ω)]
    · simp [RankCorrect]
    · intro b _ hb
      have hnot : ¬ RankCorrect (t.leafGuess ω) b := fun h => hb h.symm
      simp [hnot]
    · intro h; exact absurd (mem_univ _) h
  rw [Finset.sum_congr rfl (fun ω _ => this ω)]
  simp [Finset.sum_const]

/-- Winner: every path has exactly `(K-1)!` correct orders, so `c0 = 1/K` for every strategy. -/
theorem c0_winner {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (hK : 0 < K)
    {N : ℕ} (t : Strategy K (Fin K) N) :
    c0 (F := F) (WinnerCorrect (K := K)) t = ((K : ℕ) : F)⁻¹ := by
  unfold c0
  rw [Finset.sum_comm]
  have hcard : ∀ x : Fin K, #(univ.filter fun σ : Equiv.Perm (Fin K) => WinnerCorrect x σ) =
      (K - 1).factorial := by
    intro x
    rw [← card_perm_apply_eq hK x ⟨0, hK⟩]
    congr 1
  have : ∀ ω : Fin N → Bool, (∑ σ : Equiv.Perm (Fin K),
      if WinnerCorrect (t.leafGuess ω) σ then (2 ^ N : F)⁻¹ else 0) =
        ((K - 1).factorial : F) * (2 ^ N : F)⁻¹ := by
    intro ω
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun ω _ => this ω), Finset.sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hfac : ((K.factorial : ℕ) : F) = (K : F) * ((K - 1).factorial : F) := by
    rw [← Nat.mul_factorial_pred hK.ne']; push_cast; ring
  have hK0 : (K : F) ≠ 0 := by exact_mod_cast hK.ne'
  have hf0 : ((K - 1).factorial : F) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [hfac]
  push_cast
  field_simp

end NoisyTournament.Q4
