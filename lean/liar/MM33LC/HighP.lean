import NoisyTournaments.VolumeBound

/-!
# Q4, Theorem A: high p, the order of contact of the ranking error with 0

Shared model (LA's `NoisyTournaments/Defs.lean`); counting lemmas from LA's `VolumeBound.lean`.

* `one_sub_successR_le_of_liarSorts` (upper bound): a strategy that corrects `e` lies errs with
  probability at most `Σ_{j > e} C(N,j) p^(N-j) (1-p)^j` (`= P(Bin(N, 1-p) > e)`).
* `one_sub_successR_ge_of_not_liarSorts` (lower bound): a strategy that does not correct `e` lies errs
  with probability at least `(K!)⁻¹ p^(N-e) (1-p)^e`, for every `1/2 ≤ p ≤ 1`.
* `not_optimal_of_not_liarSorts`: if some horizon-`N` strategy corrects `e` lies, then for every `p`
  with `p > K!·2^N·(1-p)` no strategy that fails to correct `e` lies is optimal.
Together with the liar numbers (`N_K(e) = K e + S(K)` for `K ≤ 8`, liar project) this gives, as
`p → 1`, `1 - P*_R(K,N) = Θ((1-p)^(e+1))` with `e = max {e : N_K(e) ≤ N}`.
-/

namespace NoisyTournament.Q4

open Finset

variable {K : ℕ} {α : Type}

section Total

variable {F : Type*} [Field F]

/-- Path probabilities sum to one for every true order. -/
theorem sum_pathProb_one (p : F) (σ : Equiv.Perm (Fin K)) {N : ℕ} (t : Strategy K α N) :
    ∑ ω, pathProb p σ t ω = 1 := by
  have h := sum_pathProb_eq p σ t univ
  rw [h]
  have h2 : ∀ j ∈ range (N + 1),
      (#(univ.filter fun ω => t.upsets σ ω = j) : F) * (p ^ (N - j) * (1 - p) ^ j) =
        (1 - p) ^ j * p ^ (N - j) * (N.choose j : F) := by
    intro j _
    rw [card_upsets_eq σ t j]
    ring
  rw [Finset.sum_congr rfl h2, ← add_pow]
  simp

end Total

section Bounds

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Error probability as a sum over misnamed (order, path) pairs. -/
theorem one_sub_successR (p : F) {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) :
    1 - successR p t = ((K.factorial : ℕ) : F)⁻¹ *
      ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
        if t.leafGuess ω = σ then 0 else pathProb p σ t ω := by
  have hK : ((K.factorial : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  have hone : (1 : F) = ((K.factorial : ℕ) : F)⁻¹ *
      ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool, pathProb p σ t ω := by
    rw [Finset.sum_congr rfl (fun σ _ => sum_pathProb_one p σ t)]
    simp [Fintype.card_perm, hK]
  unfold successR success
  rw [hone, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : t.leafGuess ω = σ <;> simp [RankCorrect, h]

/-- **Theorem A, upper bound.** A strategy that corrects `e` lies errs with probability at most
`Σ_{j ≤ N, j > e} C(N,j) p^(N-j) (1-p)^j`. -/
theorem one_sub_successR_le_of_liarSorts {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {N e : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) N) (ht : LiarSorts e t) :
    1 - successR p t ≤ ∑ j ∈ range (N + 1),
      (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [one_sub_successR]
  have hK : ((K.factorial : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  -- each order contributes at most the tail
  have hσ : ∀ σ : Equiv.Perm (Fin K), (∑ ω : Fin N → Bool,
      if t.leafGuess ω = σ then 0 else pathProb p σ t ω) ≤ ∑ j ∈ range (N + 1),
        (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) := by
    intro σ
    calc (∑ ω : Fin N → Bool, if t.leafGuess ω = σ then 0 else pathProb p σ t ω)
        ≤ ∑ ω ∈ univ.filter (fun ω => e < t.upsets σ ω), pathProb p σ t ω := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun ω _ => ?_)
          have hpp : 0 ≤ pathProb p σ t ω := by
            rw [pathProb_eq]; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
          by_cases hu : e < t.upsets σ ω
          · simp only [hu, ite_true]
            split_ifs <;> linarith
          · have hc : t.leafGuess ω = σ := ht σ ω (by omega)
            simp [hc, hu]
      _ = ∑ j ∈ range (N + 1),
            (#((univ.filter fun ω => e < t.upsets σ ω).filter fun ω => t.upsets σ ω = j) : F) *
              (p ^ (N - j) * (1 - p) ^ j) := sum_pathProb_eq p σ t _
      _ = ∑ j ∈ range (N + 1),
            (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          congr 1
          rw [Finset.filter_filter]
          by_cases hj : e < j
          · simp only [hj, ↓reduceIte]; rw [← card_upsets_eq σ t j]
            congr 2
            exact Finset.filter_congr (fun ω _ => by constructor <;> intro h <;> [exact h.2; exact ⟨h ▸ hj, h⟩])
          · simp only [hj, ↓reduceIte]
            norm_cast
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ω _ h
            omega
  calc ((K.factorial : ℕ) : F)⁻¹ * ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
        (if t.leafGuess ω = σ then 0 else pathProb p σ t ω)
      ≤ ((K.factorial : ℕ) : F)⁻¹ * ∑ _σ : Equiv.Perm (Fin K), ∑ j ∈ range (N + 1),
          (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hσ σ))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ j ∈ range (N + 1),
          (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) := by
        rw [Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

/-- **Theorem A, lower bound.** A strategy that does not correct `e` lies errs with probability at
least `(K!)⁻¹ p^(N-e) (1-p)^e`, for every `1/2 ≤ p ≤ 1` (here `e ≤ N`). -/
theorem one_sub_successR_ge_of_not_liarSorts {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N e : ℕ}
    (he : e ≤ N) (t : Strategy K (Equiv.Perm (Fin K)) N) (ht : ¬ LiarSorts e t) :
    ((K.factorial : ℕ) : F)⁻¹ * (p ^ (N - e) * (1 - p) ^ e) ≤ 1 - successR p t := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp1
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp2
  obtain ⟨σ0, ω0, hu0, hg0⟩ : ∃ σ ω, t.upsets σ ω ≤ e ∧ t.leafGuess ω ≠ σ := by
    unfold LiarSorts at ht
    push Not at ht
    exact ht
  rw [one_sub_successR]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hnn : ∀ σ ω, 0 ≤ (if t.leafGuess ω = σ then (0 : F) else pathProb p σ t ω) := by
    intro σ ω
    split_ifs
    · exact le_rfl
    · rw [pathProb_eq]; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
  calc p ^ (N - e) * (1 - p) ^ e
      ≤ pathProb p σ0 t ω0 := by
        rw [pathProb_eq]
        exact wt_anti hp1 hp2 hu0 he
    _ = (if t.leafGuess ω0 = σ0 then (0 : F) else pathProb p σ0 t ω0) := by simp [hg0]
    _ ≤ ∑ ω : Fin N → Bool, (if t.leafGuess ω = σ0 then (0 : F) else pathProb p σ0 t ω) :=
        Finset.single_le_sum (fun ω _ => hnn σ0 ω) (mem_univ ω0)
    _ ≤ ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin N → Bool,
          (if t.leafGuess ω = σ then (0 : F) else pathProb p σ t ω) :=
        Finset.single_le_sum (f := fun σ => ∑ ω : Fin N → Bool,
          (if t.leafGuess ω = σ then (0 : F) else pathProb p σ t ω))
          (fun σ _ => Finset.sum_nonneg (fun ω _ => hnn σ ω)) (mem_univ σ0)

/-- **Theorem A, optimal strategies at high p.** If some horizon-`N` strategy corrects `e` lies
(`e ≤ N`) and `p > K!·2^N·(1-p)`, every strategy that does not correct `e` lies is strictly worse. -/
theorem successR_lt_of_not_liarSorts {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p < 1) {N e : ℕ}
    (he : e ≤ N) (hbig : ((K.factorial : ℕ) : F) * 2 ^ N * (1 - p) < p)
    (t' : Strategy K (Equiv.Perm (Fin K)) N) (ht' : LiarSorts e t')
    (t : Strategy K (Equiv.Perm (Fin K)) N) (ht : ¬ LiarSorts e t) :
    successR p t < successR p t' := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp1
  have hq0 : 0 < 1 - p := sub_pos.mpr hp2
  have hqp : 1 - p ≤ p := by linarith
  have hlow := one_sub_successR_ge_of_not_liarSorts hp1 hp2.le he t ht
  have hup := one_sub_successR_le_of_liarSorts hp0.le hp2.le t' ht'
  set T : F := ∑ j ∈ range (N + 1),
      (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) with hT
  -- each tail term: p · p^(N-j) q^j ≤ p^(N-e) q^(e+1)
  have hterm : ∀ j ∈ range (N + 1), (if e < j then (N.choose j : F) else 0) *
      (p * (p ^ (N - j) * (1 - p) ^ j)) ≤ (N.choose j : F) * (p ^ (N - e) * (1 - p) ^ (e + 1)) := by
    intro j hj
    have hjN := Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases hej : e < j
    · simp only [hej, ↓reduceIte]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      obtain ⟨k, rfl⟩ : ∃ k, j = e + 1 + k := ⟨j - (e + 1), by omega⟩
      calc p * (p ^ (N - (e + 1 + k)) * (1 - p) ^ (e + 1 + k))
          = p ^ (N - (e + 1 + k) + 1) * (1 - p) ^ (e + 1) * (1 - p) ^ k := by ring
        _ ≤ p ^ (N - (e + 1 + k) + 1) * (1 - p) ^ (e + 1) * p ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqp k)
              (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _))
        _ = p ^ (N - (e + 1 + k) + 1 + k) * (1 - p) ^ (e + 1) := by ring
        _ = p ^ (N - e) * (1 - p) ^ (e + 1) := by
            rw [show N - (e + 1 + k) + 1 + k = N - e by omega]
    · simp only [hej, ↓reduceIte, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _))
  have hpT : p * T ≤ 2 ^ N * (p ^ (N - e) * (1 - p) ^ (e + 1)) := by
    calc p * T = ∑ j ∈ range (N + 1), (if e < j then (N.choose j : F) else 0) *
          (p * (p ^ (N - j) * (1 - p) ^ j)) := by
          rw [hT, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ ∑ j ∈ range (N + 1), (N.choose j : F) * (p ^ (N - e) * (1 - p) ^ (e + 1)) :=
          Finset.sum_le_sum hterm
      _ = 2 ^ N * (p ^ (N - e) * (1 - p) ^ (e + 1)) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose N
  have hK : (0 : F) < ((K.factorial : ℕ) : F) := by exact_mod_cast Nat.factorial_pos K
  have hW : 0 < p ^ (N - e) * (1 - p) ^ e := mul_pos (pow_pos hp0 _) (pow_pos hq0 _)
  have hTlt : T < ((K.factorial : ℕ) : F)⁻¹ * (p ^ (N - e) * (1 - p) ^ e) := by
    rw [lt_inv_mul_iff₀ hK]
    have h1 : p * (((K.factorial : ℕ) : F) * T) ≤
        (((K.factorial : ℕ) : F) * 2 ^ N * (1 - p)) * (p ^ (N - e) * (1 - p) ^ e) := by
      calc p * (((K.factorial : ℕ) : F) * T) = ((K.factorial : ℕ) : F) * (p * T) := by ring
        _ ≤ ((K.factorial : ℕ) : F) * (2 ^ N * (p ^ (N - e) * (1 - p) ^ (e + 1))) :=
            mul_le_mul_of_nonneg_left hpT hK.le
        _ = (((K.factorial : ℕ) : F) * 2 ^ N * (1 - p)) * (p ^ (N - e) * (1 - p) ^ e) := by ring
    have h2 : (((K.factorial : ℕ) : F) * 2 ^ N * (1 - p)) * (p ^ (N - e) * (1 - p) ^ e) <
        p * (p ^ (N - e) * (1 - p) ^ e) := mul_lt_mul_of_pos_right hbig hW
    nlinarith
  linarith

/-- **Theorem A (order of contact).** If some horizon-`N` strategy corrects `e` lies and
`N < N_K(e+1)` (`e + 1 ≤ N`), then for every `1/2 ≤ p ≤ 1` the optimal error is squeezed between
`(K!)⁻¹ p^(N-e-1) (1-p)^(e+1)` and `P(Bin(N,1-p) > e)`: some strategy errs with probability at most
the binomial tail, and every strategy errs with probability at least the lower bound. -/
theorem highP_order {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N e : ℕ}
    (hs : LiarSortable K e N) (hn : N < liarNumber K (e + 1)) (he : e + 1 ≤ N) :
    (∃ t : Strategy K (Equiv.Perm (Fin K)) N, 1 - successR p t ≤ ∑ j ∈ range (N + 1),
        (if e < j then (N.choose j : F) else 0) * (p ^ (N - j) * (1 - p) ^ j)) ∧
    ∀ t : Strategy K (Equiv.Perm (Fin K)) N,
      ((K.factorial : ℕ) : F)⁻¹ * (p ^ (N - (e + 1)) * (1 - p) ^ (e + 1)) ≤ 1 - successR p t := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp1
  obtain ⟨t0, ht0⟩ := hs
  refine ⟨⟨t0, one_sub_successR_le_of_liarSorts hp0 hp2 t0 ht0⟩, fun t => ?_⟩
  apply one_sub_successR_ge_of_not_liarSorts hp1 hp2 he t
  intro ht
  have hmem : N ∈ {n | LiarSortable K (e + 1) n} := ⟨t, ht⟩
  have := Nat.sInf_le hmem
  unfold liarNumber at hn
  omega

end Bounds

end NoisyTournament.Q4
