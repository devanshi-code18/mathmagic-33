import NoisyTournaments.Bellman
import MM33LD.W3

/-!
# P2(c): Theorem 9 — with `r` games left the optimal game set is the same for all `p/q > C·2^r`

Setting: LA's Bellman DP `dp correct p r w` over win-count states `w` (`NoisyTournaments/Bellman.lean`;
`isOptimal_dp`: the optimum over all horizon-`N` strategies is `(1/K!)·dp N 0`, and `dp r w` is
the best value of an `r`-game continuation from `w`, `stratVal_le_dp`/`exists_stratVal_eq_dp`).
Any `K ≥ 2`, any objective, `C ≥ 1` bounding the number of orders for which one guess is correct
(`C = 2` for the K = 3 winner).

In odds units `x = p/q` every likelihood is `q^(#games) x^(agreements)`, so every continuation value is
`q^(...)` times a polynomial in `x` with natural coefficients summing to at most `C·2^r`; we
represent such a polynomial by its multiset of exponents (`evalM`). Two different such polynomials
compare the same way at every `x > C·2^r` (`cmp_const`: the largest exponent where they differ
dominates). Induction on `r` then shows: on `x > C·2^r` the value is one fixed polynomial and the
argmax sets (first game, or final guess when `r = 0`) are constant.

For K = 3 winner: `C = 2`, so with `r` games left the optimal game set is the same for all
`p/q > 2^(r+1)` (T2 Theorem 9), and `P_W(3,N)` is one polynomial for `p/q > 2^(N+1)`, attained by
one fixed strategy.
-/

namespace MM33P2

open Finset NoisyTournament

/-! ## Polynomials with natural coefficients as multisets of exponents -/

/-- `Σ_{k ∈ M} x^k` -/
noncomputable def evalM (x : ℝ) (M : Multiset ℕ) : ℝ := (M.map (fun k => x ^ k)).sum

lemma evalM_add (x : ℝ) (M M' : Multiset ℕ) : evalM x (M + M') = evalM x M + evalM x M' := by
  simp [evalM, Multiset.map_add, Multiset.sum_add]

lemma evalM_zero (x : ℝ) : evalM x 0 = 0 := by simp [evalM]

lemma evalM_nonneg {x : ℝ} (hx : 0 ≤ x) (M : Multiset ℕ) : 0 ≤ evalM x M := by
  unfold evalM
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hy
  positivity

/-- `A` has an element above all of `B` -/
def Dom (A B : Multiset ℕ) : Prop := ∃ m ∈ A, ∀ b ∈ B, b < m

lemma evalM_lt_of_dom {c : ℕ} (hc : 1 ≤ c) {x : ℝ} (hx : (c : ℝ) < x) {A B : Multiset ℕ}
    (hB : Multiset.card B ≤ c) (h : Dom A B) : evalM x B < evalM x A := by
  obtain ⟨m, hm, hb⟩ := h
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have lowA : x ^ m ≤ evalM x A := by
    unfold evalM
    apply Multiset.single_le_sum
    · intro y hy; obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hy; positivity
    · exact Multiset.mem_map_of_mem _ hm
  rcases Multiset.empty_or_exists_mem B with hB0 | ⟨b0, hb0⟩
  · subst hB0; rw [evalM_zero]; exact lt_of_lt_of_le (by positivity) lowA
  · have hm1 : 1 ≤ m := by have := hb b0 hb0; omega
    have upB : evalM x B ≤ (Multiset.card B : ℝ) * x ^ (m - 1) := by
      unfold evalM
      have := Multiset.sum_le_card_nsmul (B.map (fun k => x ^ k)) (x ^ (m - 1)) (by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hy
        exact pow_le_pow_right₀ hx1 (by have := hb k hk; omega))
      rw [Multiset.card_map, nsmul_eq_mul] at this
      exact this
    have hcB : (Multiset.card B : ℝ) ≤ c := by exact_mod_cast hB
    have hxm : x ^ m = x * x ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : (Multiset.card B : ℝ) * x ^ (m - 1) < x ^ m := by
      rw [hxm]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hcB hx) (by positivity)
    linarith

lemma dom_or (A B : Multiset ℕ) (hd : ∀ a ∈ A, a ∉ B) (hne : A + B ≠ 0) : Dom A B ∨ Dom B A := by
  have hfne : (A + B).toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨a, Multiset.mem_toFinset.2 ha⟩
  set m := (A + B).toFinset.max' hfne with hm
  have hmem : m ∈ A + B := Multiset.mem_toFinset.1 (Finset.max'_mem _ hfne)
  have hle : ∀ y ∈ A + B, y ≤ m := fun y hy => Finset.le_max' _ y (Multiset.mem_toFinset.2 hy)
  rcases Multiset.mem_add.1 hmem with hA | hB
  · left
    refine ⟨m, hA, fun b hb => lt_of_le_of_ne (hle b (Multiset.mem_add.2 (Or.inr hb))) ?_⟩
    rintro rfl; exact hd _ hA hb
  · right
    refine ⟨m, hB, fun a ha => lt_of_le_of_ne (hle a (Multiset.mem_add.2 (Or.inl ha))) ?_⟩
    rintro rfl; exact hd _ ha hB

/-- **Comparison is constant beyond the coefficient sum.** Two polynomials with natural
coefficients summing to at most `c ≥ 1` are equal, or one is strictly smaller at every `x > c`. -/
theorem cmp_const {c : ℕ} (hc : 1 ≤ c) {M M' : Multiset ℕ} (hM : Multiset.card M ≤ c)
    (hM' : Multiset.card M' ≤ c) :
    M = M' ∨ (∀ x : ℝ, (c : ℝ) < x → evalM x M < evalM x M') ∨
      (∀ x : ℝ, (c : ℝ) < x → evalM x M' < evalM x M) := by
  set A := M - M'
  set B := M' - M
  have eA : A + M ∩ M' = M := Multiset.sub_add_inter M M'
  have eB : B + M ∩ M' = M' := by rw [Multiset.inter_comm]; exact Multiset.sub_add_inter M' M
  have cA : Multiset.card A ≤ c := (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans hM
  have cB : Multiset.card B ≤ c := (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans hM'
  have hd : ∀ a ∈ A, a ∉ B := by
    intro a ha hb
    rw [← Multiset.count_pos, Multiset.count_sub] at ha hb
    omega
  have key : ∀ x, evalM x M - evalM x M' = evalM x A - evalM x B := by
    intro x
    have h1 : evalM x M = evalM x A + evalM x (M ∩ M') := by rw [← evalM_add, eA]
    have h2 : evalM x M' = evalM x B + evalM x (M ∩ M') := by rw [← evalM_add, eB]
    rw [h1, h2]; ring
  by_cases h0 : A + B = 0
  · left
    have hA : A = 0 := by
      have := congrArg Multiset.card h0; rw [Multiset.card_add, Multiset.card_zero] at this
      exact Multiset.card_eq_zero.1 (by omega)
    have hB : B = 0 := by
      have := congrArg Multiset.card h0; rw [Multiset.card_add, Multiset.card_zero] at this
      exact Multiset.card_eq_zero.1 (by omega)
    calc M = A + M ∩ M' := eA.symm
      _ = B + M ∩ M' := by rw [hA, hB]
      _ = M' := eB
  · right
    rcases dom_or A B hd h0 with h | h
    · right; intro x hx
      have := evalM_lt_of_dom hc hx cB h
      have := key x; linarith
    · left; intro x hx
      have := evalM_lt_of_dom hc hx cA h
      have := key x; linarith

/-- **A fixed argmax beyond the coefficient sum.** Among finitely many polynomials with natural
coefficients summing to at most `c ≥ 1`, one is a maximum at every `x > c`, and at every `x > c`
exactly the polynomials equal to it attain the maximum. -/
theorem exists_best {ι : Type*} [Fintype ι] [Nonempty ι] (N : ι → Multiset ℕ) {c : ℕ} (hc : 1 ≤ c)
    (hN : ∀ i, Multiset.card (N i) ≤ c) :
    ∃ i₀, ∀ x : ℝ, (c : ℝ) < x → ∀ i,
      evalM x (N i) ≤ evalM x (N i₀) ∧ (evalM x (N i) = evalM x (N i₀) ↔ N i = N i₀) := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => evalM ((c : ℝ) + 1) (N i))
  refine ⟨i₀, fun x hx i => ?_⟩
  rcases cmp_const hc (hN i) (hN i₀) with h | h | h
  · rw [h]; exact ⟨le_rfl, by simp⟩
  · have := h x hx
    exact ⟨this.le, ⟨fun e => absurd e (ne_of_lt this), fun e => by rw [e] at this; exact absurd this (lt_irrefl _)⟩⟩
  · have := h ((c : ℝ) + 1) (by linarith)
    exact absurd (hi₀ i) (not_le.2 this)

/-! ## Odds-unit form of the likelihoods -/

variable {K : ℕ} {α : Type}

/-- number of games recorded in `w` -/
def tot (w : Wins K) : ℕ := ∑ a, ∑ b, w a b

/-- games of `w` won by the better player of `σ` -/
def agr (σ : Equiv.Perm (Fin K)) (w : Wins K) : ℕ := ∑ a, ∑ b, if Better σ a b then w a b else 0

lemma tot_addWin (w : Wins K) (i j : Fin K) : tot (addWin w i j) = tot w + 1 := by
  have h : ∀ a b, addWin w i j a b = w a b + (if a = i then (if b = j then 1 else 0) else 0) := by
    intro a b; unfold addWin; by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]
  simp only [tot, h, Finset.sum_add_distrib]
  simp

lemma lik_eq (p : ℝ) (hp1 : p < 1) (σ : Equiv.Perm (Fin K)) (w : Wins K) :
    lik p σ w = (1 - p) ^ tot w * (p / (1 - p)) ^ agr σ w := by
  have hq : (1 - p) ≠ 0 := by intro h; linarith
  have e : ∀ a b, winProb p σ a b ^ w a b =
      (1 - p) ^ w a b * (p / (1 - p)) ^ (if Better σ a b then w a b else 0) := by
    intro a b
    unfold winProb
    split_ifs
    · rw [← mul_pow]; congr 1; field_simp
    · simp
  simp only [lik, e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, tot, agr]

variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]

/-- exponents of the leaf polynomial of guess `g` at state `w` -/
def leafM (g : α) (w : Wins K) : Multiset ℕ :=
  (univ.filter (fun σ => correct g σ)).val.map (fun σ => agr σ w)

lemma leafSum_eq (p : ℝ) (hp1 : p < 1) (g : α) (w : Wins K) :
    (∑ σ, if correct g σ then lik p σ w else 0) =
      (1 - p) ^ tot w * evalM (p / (1 - p)) (leafM correct g w) := by
  rw [← Finset.sum_filter]
  simp only [lik_eq p hp1, leafM, evalM, Multiset.map_map, Function.comp_def]
  rw [← Finset.mul_sum]
  rfl

lemma card_leafM (g : α) (w : Wins K) :
    Multiset.card (leafM correct g w) = (univ.filter (fun σ => correct g σ)).card := by
  simp [leafM]; rfl

/-! ## Theorem 9 -/

variable [Fintype α] [Nonempty α]

/-- value of playing `e = (i, j)` first, then optimally for `r` more games -/
noncomputable def cand (p : ℝ) (r : ℕ) (w : Wins K) (e : Fin K × Fin K) : ℝ :=
  dp correct p r (addWin w e.1 e.2) + dp correct p r (addWin w e.2 e.1)

/-- the optimal first games with `r + 1` games left at state `w` -/
noncomputable def optFirst (p : ℝ) (r : ℕ) (w : Wins K) : Finset (Fin K × Fin K) :=
  (pairs K).filter (fun e => cand correct p r w e = dp correct p (r + 1) w)

/-- the optimal final guesses at state `w` -/
noncomputable def optGuess (p : ℝ) (w : Wins K) : Finset α :=
  univ.filter (fun g => (∑ σ, if correct g σ then lik p σ w else 0) = leafVal correct p w)

/-- semantics: `e ∈ optFirst p r w` iff some optimal `(r+1)`-game continuation from `w` (value
`dp (r+1) w`, the maximum over all continuations by `stratVal_le_dp`) starts with the game `e` -/
theorem mem_optFirst_iff (hK : 2 ≤ K) (p : ℝ) (r : ℕ) (w : Wins K) (e : Fin K × Fin K) :
    e ∈ optFirst correct p r w ↔ ∃ (h : e.1 ≠ e.2) (a b : Strategy K α r),
      stratVal correct p (.game e.1 e.2 h a b) w = dp correct p (r + 1) w := by
  constructor
  · intro he
    obtain ⟨hp, heq⟩ := Finset.mem_filter.1 he
    obtain ⟨a, ha⟩ := exists_stratVal_eq_dp correct hK p r (addWin w e.1 e.2)
    obtain ⟨b, hb⟩ := exists_stratVal_eq_dp correct hK p r (addWin w e.2 e.1)
    exact ⟨mem_pairs.1 hp, a, b, by simp only [stratVal, ha, hb]; exact heq⟩
  · rintro ⟨h, a, b, hab⟩
    have hp : e ∈ pairs K := mem_pairs.2 h
    refine Finset.mem_filter.2 ⟨hp, le_antisymm ?_ ?_⟩
    · have hne : (pairs K).Nonempty := ⟨e, hp⟩
      simp only [dp, hne, dite_true]
      exact Finset.le_sup' (fun x : Fin K × Fin K => dp correct p r (addWin w x.1 x.2)
        + dp correct p r (addWin w x.2 x.1)) hp
    · rw [← hab]
      simp only [stratVal, cand]
      exact add_le_add (stratVal_le_dp correct p a _) (stratVal_le_dp correct p b _)

omit [Fintype α] [Nonempty α] in
lemma odds_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < p / (1 - p) :=
  div_pos hp0 (by linarith)

/-- **Value polynomial.** For every `r` and state `w` there is one polynomial `M` (natural
coefficients, sum `≤ C·2^r`) with `dp p r w = q^(tot w + r) · M(p/q)` for every `p` with
`p/q > C·2^r`. -/
theorem dp_poly (hK : 2 ≤ K) (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ g, (univ.filter (fun σ => correct g σ)).card ≤ C) :
    ∀ (r : ℕ) (w : Wins K), ∃ M : Multiset ℕ, Multiset.card M ≤ C * 2 ^ r ∧
      ∀ p : ℝ, 0 < p → p < 1 → ((C * 2 ^ r : ℕ) : ℝ) < p / (1 - p) →
        dp correct p r w = (1 - p) ^ (tot w + r) * evalM (p / (1 - p)) M := by
  intro r
  induction r with
  | zero =>
    intro w
    obtain ⟨g₀, hg₀⟩ := exists_best (fun g => leafM correct g w) (c := C) hC1
      (fun g => by rw [card_leafM]; exact hC g)
    refine ⟨leafM correct g₀ w, by rw [card_leafM]; simpa using hC g₀, fun p hp0 hp1 hx => ?_⟩
    simp only [pow_zero, mul_one, Nat.cast_mul, Nat.cast_one] at hx
    have hx' : (C : ℝ) < p / (1 - p) := by simpa using hx
    simp only [dp, leafVal, add_zero]
    apply le_antisymm
    · apply Finset.sup'_le
      intro g _
      rw [leafSum_eq correct p hp1]
      exact mul_le_mul_of_nonneg_left (hg₀ _ hx' g).1 (by have : 0 < 1 - p := (by linarith); positivity)
    · rw [← leafSum_eq correct p hp1]
      exact Finset.le_sup' (fun g : α => ∑ σ, if correct g σ then lik p σ w else 0) (mem_univ g₀)
  | succ r ih =>
    intro w
    choose Mc hMc hMv using ih
    let Nf : ↥(pairs K) → Multiset ℕ := fun e => Mc (addWin w e.1.1 e.1.2) + Mc (addWin w e.1.2 e.1.1)
    have hNc : ∀ e, Multiset.card (Nf e) ≤ C * 2 ^ (r + 1) := by
      intro e; simp only [Nf, Multiset.card_add]
      have := hMc (addWin w e.1.1 e.1.2); have := hMc (addWin w e.1.2 e.1.1); rw [pow_succ]; nlinarith
    have : Nonempty ↥(pairs K) := ⟨⟨_, (pairs_nonempty hK).choose_spec⟩⟩
    obtain ⟨e₀, he₀⟩ := exists_best Nf (Nat.one_le_iff_ne_zero.2 (by positivity)) hNc
    refine ⟨Nf e₀, hNc e₀, fun p hp0 hp1 hx => ?_⟩
    have hx' : ((C * 2 ^ r : ℕ) : ℝ) < p / (1 - p) := by
      refine lt_of_le_of_lt ?_ hx; exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hcand : ∀ e : ↥(pairs K), cand correct p r w e.1 =
        (1 - p) ^ (tot w + (r + 1)) * evalM (p / (1 - p)) (Nf e) := by
      intro e
      simp only [cand, Nf, hMv _ p hp0 hp1 hx', tot_addWin, evalM_add]
      ring
    have hq : 0 ≤ (1 - p) ^ (tot w + (r + 1)) := by have : 0 < 1 - p := (by linarith); positivity
    have hne := pairs_nonempty hK
    simp only [dp, hne, dite_true]
    apply le_antisymm
    · apply Finset.sup'_le
      intro e he
      have := hcand ⟨e, he⟩
      simp only [cand] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (he₀ _ (by exact_mod_cast hx) ⟨e, he⟩).1 hq
    · have := hcand e₀
      simp only [cand] at this
      rw [← this]
      exact Finset.le_sup' (fun x : Fin K × Fin K => dp correct p r (addWin w x.1 x.2)
        + dp correct p r (addWin w x.2 x.1)) e₀.2

/-- **Theorem 9 (any K, any objective).** With `r + 1` games left, the set of optimal first games
at any state `w` is the same for all `p, p' ∈ (0,1)` with odds `p/q, p'/q' > C·2^(r+1)`. -/
theorem thm9_optFirst (hK : 2 ≤ K) (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ g, (univ.filter (fun σ => correct g σ)).card ≤ C) (r : ℕ) (w : Wins K)
    (p p' : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp0' : 0 < p') (hp1' : p' < 1)
    (hx : ((C * 2 ^ (r + 1) : ℕ) : ℝ) < p / (1 - p))
    (hx' : ((C * 2 ^ (r + 1) : ℕ) : ℝ) < p' / (1 - p')) :
    optFirst correct p r w = optFirst correct p' r w := by
  choose Mc hMc hMv using dp_poly correct hK C hC1 hC r
  let Nf : ↥(pairs K) → Multiset ℕ := fun e => Mc (addWin w e.1.1 e.1.2) + Mc (addWin w e.1.2 e.1.1)
  have hNc : ∀ e, Multiset.card (Nf e) ≤ C * 2 ^ (r + 1) := by
    intro e; simp only [Nf, Multiset.card_add]
    have := hMc (addWin w e.1.1 e.1.2); have := hMc (addWin w e.1.2 e.1.1); rw [pow_succ]; nlinarith
  have : Nonempty ↥(pairs K) := ⟨⟨_, (pairs_nonempty hK).choose_spec⟩⟩
  obtain ⟨e₀, he₀⟩ := exists_best Nf (Nat.one_le_iff_ne_zero.2 (by positivity)) hNc
  -- at any admissible `p`, membership is `Nf e = Nf e₀`
  have charac : ∀ p : ℝ, 0 < p → p < 1 → ((C * 2 ^ (r + 1) : ℕ) : ℝ) < p / (1 - p) →
      ∀ e (he : e ∈ pairs K), (e ∈ optFirst correct p r w ↔ Nf ⟨e, he⟩ = Nf e₀) := by
    intro p hp0 hp1 hx e he
    have hx2 : ((C * 2 ^ r : ℕ) : ℝ) < p / (1 - p) := by
      refine lt_of_le_of_lt ?_ hx; exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hcand : ∀ e : ↥(pairs K), cand correct p r w e.1 =
        (1 - p) ^ (tot w + (r + 1)) * evalM (p / (1 - p)) (Nf e) := by
      intro e
      simp only [cand, Nf, hMv _ p hp0 hp1 hx2, tot_addWin, evalM_add]
      ring
    have hqpos : 0 < (1 - p) ^ (tot w + (r + 1)) := by have : 0 < 1 - p := (by linarith); positivity
    have hdp : dp correct p (r + 1) w = (1 - p) ^ (tot w + (r + 1)) * evalM (p / (1 - p)) (Nf e₀) := by
      have hne := pairs_nonempty hK
      simp only [dp, hne, dite_true]
      apply le_antisymm
      · apply Finset.sup'_le
        intro e he
        have := hcand ⟨e, he⟩
        simp only [cand] at this
        rw [this]
        exact mul_le_mul_of_nonneg_left (he₀ _ (by exact_mod_cast hx) ⟨e, he⟩).1 hqpos.le
      · have := hcand e₀
        simp only [cand] at this
        rw [← this]
        exact Finset.le_sup' (fun x : Fin K × Fin K => dp correct p r (addWin w x.1 x.2)
          + dp correct p r (addWin w x.2 x.1)) e₀.2
    simp only [optFirst, Finset.mem_filter, he, true_and]
    rw [hcand ⟨e, he⟩, hdp, mul_right_inj' hqpos.ne']
    exact (he₀ _ (by exact_mod_cast hx) ⟨e, he⟩).2
  ext e
  by_cases he : e ∈ pairs K
  · rw [charac p hp0 hp1 hx e he, charac p' hp0' hp1' hx' e he]
  · simp [optFirst, he]

/-- **Theorem 9, `r = 0` (final guess).** The set of optimal guesses at any state is the same for
all `p, p'` with odds `> C`. -/
theorem thm9_optGuess (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ g, (univ.filter (fun σ => correct g σ)).card ≤ C) (w : Wins K)
    (p p' : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp0' : 0 < p') (hp1' : p' < 1)
    (hx : (C : ℝ) < p / (1 - p)) (hx' : (C : ℝ) < p' / (1 - p')) :
    optGuess correct p w = optGuess correct p' w := by
  obtain ⟨g₀, hg₀⟩ := exists_best (fun g => leafM correct g w) (c := C) hC1
    (fun g => by rw [card_leafM]; exact hC g)
  have charac : ∀ p : ℝ, 0 < p → p < 1 → (C : ℝ) < p / (1 - p) →
      ∀ g, (g ∈ optGuess correct p w ↔ leafM correct g w = leafM correct g₀ w) := by
    intro p hp0 hp1 hx g
    have hqpos : 0 < (1 - p) ^ tot w := by have : 0 < 1 - p := (by linarith); positivity
    have hlv : leafVal correct p w = (1 - p) ^ tot w * evalM (p / (1 - p)) (leafM correct g₀ w) := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro g _
        rw [leafSum_eq correct p hp1]
        exact mul_le_mul_of_nonneg_left (hg₀ _ hx g).1 hqpos.le
      · rw [← leafSum_eq correct p hp1]
        exact Finset.le_sup' (fun g : α => ∑ σ, if correct g σ then lik p σ w else 0) (mem_univ g₀)
    simp only [optGuess, Finset.mem_filter, mem_univ, true_and]
    rw [leafSum_eq correct p hp1, hlv, mul_right_inj' hqpos.ne']
    exact (hg₀ _ hx g).2
  ext g
  rw [charac p hp0 hp1 hx g, charac p' hp0' hp1' hx' g]

/-! ## Strategy polynomials -/

/-- exponents of the polynomial of a fixed continuation strategy `t` from state `w` -/
def stratM : {n : ℕ} → Strategy K α n → Wins K → Multiset ℕ
  | _, .leaf g, w => leafM correct g w
  | _, .game i j _ a b, w => stratM a (addWin w i j) + stratM b (addWin w j i)

omit [Fintype α] [Nonempty α] in
theorem stratVal_eq_stratM (p : ℝ) (hp1 : p < 1) : ∀ {n : ℕ} (t : Strategy K α n) (w : Wins K),
    stratVal correct p t w = (1 - p) ^ (tot w + n) * evalM (p / (1 - p)) (stratM correct t w) := by
  intro n t
  induction t with
  | leaf g => intro w; simp only [stratVal, stratM, add_zero]; exact leafSum_eq correct p hp1 g w
  | @game n i j h a b iha ihb =>
    intro w
    simp only [stratVal, stratM, iha, ihb, tot_addWin, evalM_add]
    ring

omit [Fintype α] [Nonempty α] in
theorem card_stratM (C : ℕ) (hC : ∀ g, (univ.filter (fun σ => correct g σ)).card ≤ C) :
    ∀ {n : ℕ} (t : Strategy K α n) (w : Wins K), Multiset.card (stratM correct t w) ≤ C * 2 ^ n := by
  intro n t
  induction t with
  | leaf g => intro w; simp only [stratM, pow_zero, mul_one]; rw [card_leafM]; exact hC g
  | @game n i j h a b iha ihb =>
    intro w
    simp only [stratM, Multiset.card_add]
    have := iha (addWin w i j); have := ihb (addWin w j i)
    have e : C * 2 ^ (n + 1) = 2 * (C * 2 ^ n) := by ring
    omega

/-- **One polynomial, one strategy, near `p = 1`.** For horizon `N` there is a single strategy `t`
and polynomial `M` such that for every `p ∈ (0,1)` with `p/q > C·2^N`: `t` is optimal and its success
probability (= the optimum) is `(1/K!) q^N M(p/q)`. -/
theorem optimal_high_odds (hK : 2 ≤ K) (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ g, (univ.filter (fun σ => correct g σ)).card ≤ C) (N : ℕ) :
    ∃ (t : Strategy K α N) (M : Multiset ℕ), Multiset.card M ≤ C * 2 ^ N ∧
      stratM correct t (fun _ _ => 0) = M ∧
      ∀ p : ℝ, 0 < p → p < 1 → ((C * 2 ^ N : ℕ) : ℝ) < p / (1 - p) →
        IsOptimal correct p N (success correct p t) ∧
        success correct p t = ((K.factorial : ℕ) : ℝ)⁻¹ * ((1 - p) ^ N * evalM (p / (1 - p)) M) := by
  obtain ⟨M, hMc, hMv⟩ := dp_poly correct hK C hC1 hC N (fun _ _ => 0)
  -- an optimal strategy at the sample point `x₀ = C·2^N + 1`
  set c : ℕ := C * 2 ^ N
  set x₀ : ℝ := (c : ℝ) + 1
  set p₀ : ℝ := x₀ / (1 + x₀)
  have hx₀ : 0 < x₀ := by positivity
  have hp₀0 : 0 < p₀ := by positivity
  have hp₀1 : p₀ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1x : (1 + x₀) ≠ 0 := by positivity
  have hp₀e : p₀ * (1 + x₀) = x₀ := by simp only [p₀]; field_simp
  have hq₀ : 1 - p₀ = 1 / (1 + x₀) := by
    rw [eq_div_iff h1x]; linarith [hp₀e]
  have hodds : p₀ / (1 - p₀) = x₀ := by
    rw [hq₀, div_div_eq_mul_div, div_one, hp₀e]
  obtain ⟨t, ht⟩ := exists_stratVal_eq_dp correct hK p₀ N (fun _ _ => 0)
  have htot : tot (fun _ _ => 0 : Wins K) = 0 := by simp [tot]
  have hcard := card_stratM correct C hC t (fun _ _ => 0)
  have heq : stratM correct t (fun _ _ => 0) = M := by
    rcases cmp_const (Nat.one_le_iff_ne_zero.2 (by positivity)) hcard hMc with h | h | h
    · exact h
    · exfalso
      have h1 := h x₀ (by linarith)
      have := hMv p₀ hp₀0 hp₀1 (by rw [hodds]; linarith)
      rw [← ht, stratVal_eq_stratM correct p₀ hp₀1, htot, hodds] at this
      have hq : 0 < (1 - p₀) ^ (0 + N) := by have : 0 < 1 - p₀ := (by linarith); positivity
      rw [mul_right_inj' hq.ne'] at this
      linarith
    · exfalso
      have h1 := h x₀ (by linarith)
      have := hMv p₀ hp₀0 hp₀1 (by rw [hodds]; linarith)
      rw [← ht, stratVal_eq_stratM correct p₀ hp₀1, htot, hodds] at this
      have hq : 0 < (1 - p₀) ^ (0 + N) := by have : 0 < 1 - p₀ := (by linarith); positivity
      rw [mul_right_inj' hq.ne'] at this
      linarith
  refine ⟨t, M, hMc, heq, fun p hp0 hp1 hx => ?_⟩
  have hval : success correct p t = ((K.factorial : ℕ) : ℝ)⁻¹ * ((1 - p) ^ N * evalM (p / (1 - p)) M) := by
    rw [success_eq_stratVal, stratVal_eq_stratM correct p hp1, heq, htot, zero_add]
  refine ⟨?_, hval⟩
  have hopt := isOptimal_dp correct hK p N
  have : success correct p t = ((K.factorial : ℕ) : ℝ)⁻¹ * dp correct p N (fun _ _ => 0) := by
    rw [hval, hMv p hp0 hp1 hx, htot, zero_add]
  rw [this]; exact hopt

/-! ## K = 3 winner (T2 Theorem 9) -/

lemma card_winner3 (g : Fin 3) : (univ.filter (fun σ : Equiv.Perm (Fin 3) => WinnerCorrect g σ)).card = 2 := by
  revert g; decide

/-- **T2 Theorem 9 (K = 3 winner).** With `r + 1` games left, at every state the set of optimal
first games is the same for all `p, p'` with `p/q, p'/q' > 2^(r+2)` (i.e. with `r` games left, for
`p/q > 2^(r+1)`); with no games left the optimal guess set is the same for all `p/q > 2`. -/
theorem w3_thm9 (r : ℕ) (w : Wins 3) (p p' : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp0' : 0 < p')
    (hp1' : p' < 1) (hx : (2 : ℝ) ^ (r + 2) < p / (1 - p)) (hx' : (2 : ℝ) ^ (r + 2) < p' / (1 - p')) :
    optFirst (α := Fin 3) WinnerCorrect p r w = optFirst (α := Fin 3) WinnerCorrect p' r w := by
  have e : ((2 * 2 ^ (r + 1) : ℕ) : ℝ) = 2 ^ (r + 2) := by push_cast; ring
  exact thm9_optFirst WinnerCorrect (by norm_num) 2 (by norm_num) (fun g => (card_winner3 g).le) r w
    p p' hp0 hp1 hp0' hp1' (by rw [e]; exact hx) (by rw [e]; exact hx')

theorem w3_thm9_guess (w : Wins 3) (p p' : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp0' : 0 < p')
    (hp1' : p' < 1) (hx : (2 : ℝ) < p / (1 - p)) (hx' : (2 : ℝ) < p' / (1 - p')) :
    optGuess (α := Fin 3) WinnerCorrect p w = optGuess (α := Fin 3) WinnerCorrect p' w :=
  thm9_optGuess WinnerCorrect 2 (by norm_num) (fun g => (card_winner3 g).le) w p p' hp0 hp1 hp0' hp1'
    (by exact_mod_cast hx) (by exact_mod_cast hx')

/-- **`P_W(3,N)` is one polynomial for `p/q > 2^(N+1)`**, attained by one fixed strategy. -/
theorem w3_high_odds (N : ℕ) :
    ∃ (t : Strategy 3 (Fin 3) N) (M : Multiset ℕ), Multiset.card M ≤ 2 ^ (N + 1) ∧
      stratM (α := Fin 3) WinnerCorrect t (fun _ _ => 0) = M ∧
      ∀ p : ℝ, 0 < p → p < 1 → (2 : ℝ) ^ (N + 1) < p / (1 - p) →
        IsOptimalW p 3 N (successW p t) ∧
        successW p t = (1 / 6) * ((1 - p) ^ N * evalM (p / (1 - p)) M) := by
  obtain ⟨t, M, hc, hM, h⟩ := optimal_high_odds (α := Fin 3) WinnerCorrect (by norm_num) 2 (by norm_num)
    (fun g => (card_winner3 g).le) N
  refine ⟨t, M, by rw [pow_succ]; linarith, hM, fun p hp0 hp1 hx => ?_⟩
  have e : ((2 * 2 ^ N : ℕ) : ℝ) = 2 ^ (N + 1) := by push_cast; ring
  obtain ⟨h1, h2⟩ := h p hp0 hp1 (by rw [e]; exact hx)
  refine ⟨h1, ?_⟩
  rw [successW, h2]; norm_num [Nat.factorial]

end MM33P2
