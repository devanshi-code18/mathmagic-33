import MM33P2.Thm9
import MM33P2.LiarWin

/-!
# P2(d): Proposition 6 — the high-`p` piece of `P_W(3,N)` is liar-optimal

For a strategy `t` of horizon `N` let `a_j(t) = #{(σ, ω) : the guess at ω is the best player of σ and
σ has exactly j upsets on ω}` (`acoef`). Then `successW p t = (1/6) Σ_j a_j(t) p^(N-j) q^j`
(`successW_eq_acoef`) and `a_j(t) ≤ 6·C(N,j)` (`acoef_le`), with equality for all `j ≤ e` iff `t`
picks the best player against `e` lies (`liarPicks_iff_acoef`).

**Proposition 6** (`w3_prop6`). For `N ≥ 2`, `e = ⌊(N-2)/3⌋`: there is a strategy optimal for every
`p` with `p/q > 2^(N+1)` (the piece of `P_W(3,N)` next to `p = 1`), every strategy optimal for all `p`
in some range `p/q > x₁` has the same coefficients `a_j`, and `a_j = 6·C(N,j)` for `j ≤ e`,
`a_(e+1) < 6·C(N,e+1)`. Proof: the optimum near `p = 1` maximises `(a_0, a_1, …)` lexicographically
(largest exponent dominates, `Thm9`), the liar strategy `ub` (`3e + 2 ≤ N`) attains `6·C(N,j)` for all
`j ≤ e`, and `a_j = 6·C(N,j)` for all `j ≤ e + 1` would pick against `e + 1` lies with fewer than
`3(e+1) + 2` games (`not_picks_of_le`).
-/

namespace MM33P2

open Finset NoisyTournament MM33K3

/-! ## Counting paths by upsets -/

section count

variable {K : ℕ} {α : Type}

/-- the number of paths with exactly `j` upsets of a fixed order is `C(n, j)` -/
theorem card_upsets_eq (σ : Equiv.Perm (Fin K)) : ∀ {n : ℕ} (t : Strategy K α n) (j : ℕ),
    (∑ ω : Fin n → Bool, if t.upsets σ ω = j then 1 else 0) = n.choose j := by
  intro n t
  induction t with
  | leaf g => intro j; cases j <;> simp [Strategy.upsets]
  | @game n i j0 h a b iha ihb =>
    intro j
    rw [sum_succ_bool]
    simp only [Strategy.upsets, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false]
    rw [Finset.sum_add_distrib]
    have H1 : ∀ (t' : Strategy K α n), (∀ j, (∑ ω : Fin n → Bool, if t'.upsets σ ω = j then 1 else 0) =
        n.choose j) → ∀ j, (∑ ω : Fin n → Bool, if 1 + t'.upsets σ ω = j then 1 else 0) =
          if j = 0 then 0 else n.choose (j - 1) := by
      intro t' ih j
      rcases j with _ | j
      · simp
      · have : ∀ ω, (1 + t'.upsets σ ω = j + 1) ↔ (t'.upsets σ ω = j) := fun ω => by omega
        simp only [this, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
        exact ih j
    have hs := better_swap σ h
    have pas : n.choose j + (if j = 0 then 0 else n.choose (j - 1)) = (n + 1).choose j := by
      rcases j with _ | j
      · simp
      · simp [Nat.choose_succ_succ, add_comm]
    by_cases hb : Better σ i j0
    · have hb' : ¬ Better σ j0 i := by rw [hs]; exact not_not.2 hb
      simp only [hb, hb', ite_true, ite_false, zero_add]
      rw [iha j, H1 b ihb j, pas]
    · have hb' : Better σ j0 i := by rw [hs]; exact hb
      simp only [hb, hb', ite_true, ite_false, zero_add]
      rw [H1 a iha j, ihb j, add_comm, pas]

/-- `agr + ups = tot` (each recorded game agrees with `σ` or is an upset of `σ`) -/
lemma agr_add_ups (σ : Equiv.Perm (Fin K)) (w : Wins K) (hw : ∀ a, w a a = 0) :
    agr σ w + ups σ w = tot w := by
  simp only [agr, ups, tot, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : a = b
  · subst hab; simp [hw, Better]
  · have := better_swap σ hab
    by_cases h1 : Better σ a b
    · have : ¬ Better σ b a := by rw [this]; exact not_not.2 h1
      simp [h1, this]
    · have : Better σ b a := by rw [this]; exact h1
      simp [h1, this]

lemma tot_finWins : ∀ {n : ℕ} (t : Strategy K α n) (w : Wins K) (ω : Fin n → Bool),
    tot (finWins t w ω) = tot w + n := by
  intro n t
  induction t with
  | leaf g => intro w ω; rfl
  | @game n i j h a b iha ihb =>
    intro w ω; simp only [finWins]; split_ifs
    · rw [iha, tot_addWin]; ring
    · rw [ihb, tot_addWin]; ring

lemma agr_finWins (σ : Equiv.Perm (Fin K)) {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool) :
    agr σ (finWins t (fun _ _ => 0) ω) = n - t.upsets σ ω ∧ t.upsets σ ω ≤ n := by
  have h1 := agr_add_ups σ (finWins t (fun _ _ => 0) ω)
    (fun a => by
      have := finWins_diag t (fun _ _ => 0) (fun _ => rfl) ω a; exact this)
  rw [tot_finWins, ← upsets_eq_ups] at h1
  have : tot (fun _ _ => 0 : Wins K) = 0 := by simp [tot]
  omega

end count

/-! ## The coefficients `a_j` -/

/-- `a_j(t)`: (order, path) pairs with exactly `j` upsets whose leaf guess is that order's winner -/
def acoef {N : ℕ} (t : Strategy 3 (Fin 3) N) (j : ℕ) : ℕ :=
  ∑ σ : Ord3, ∑ ω : Fin N → Bool,
    if WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j then 1 else 0

lemma card_ord3 : Fintype.card Ord3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

theorem acoef_le {N : ℕ} (t : Strategy 3 (Fin 3) N) (j : ℕ) : acoef t j ≤ 6 * N.choose j := by
  have : ∑ σ : Ord3, ∑ ω : Fin N → Bool, (if t.upsets σ ω = j then 1 else 0) = 6 * N.choose j := by
    simp only [card_upsets_eq, Finset.sum_const, Finset.card_univ, card_ord3, smul_eq_mul]
  rw [← this]
  apply Finset.sum_le_sum; intro σ _
  apply Finset.sum_le_sum; intro ω _
  split_ifs <;> simp_all

theorem acoef_eq_iff {N : ℕ} (t : Strategy 3 (Fin 3) N) (j : ℕ) :
    acoef t j = 6 * N.choose j ↔ ∀ σ ω, t.upsets σ ω = j → WinnerCorrect (t.leafGuess ω) σ := by
  have htot : ∑ σ : Ord3, ∑ ω : Fin N → Bool, (if t.upsets σ ω = j then 1 else 0) = 6 * N.choose j := by
    simp only [card_upsets_eq, Finset.sum_const, Finset.card_univ, card_ord3, smul_eq_mul]
  rw [← htot]
  have hle : ∀ σ ∈ (univ : Finset Ord3), (∑ ω : Fin N → Bool,
      if WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j then 1 else 0) ≤
      ∑ ω : Fin N → Bool, (if t.upsets σ ω = j then 1 else 0) := by
    intro σ _; apply Finset.sum_le_sum; intro ω _; split_ifs <;> simp_all
  unfold acoef
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h σ ω hu
    have h1 := h σ (mem_univ _)
    have hle2 : ∀ ω ∈ (univ : Finset (Fin N → Bool)),
        (if WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j then 1 else 0) ≤
        (if t.upsets σ ω = j then 1 else 0) := by intro ω _; split_ifs <;> simp_all
    rw [Finset.sum_eq_sum_iff_of_le hle2] at h1
    have := h1 ω (mem_univ _)
    by_contra hc
    simp [hc, hu] at this
  · intro h σ _
    apply Finset.sum_congr rfl; intro ω _
    by_cases hu : t.upsets σ ω = j
    · simp [hu, h σ ω hu]
    · simp [hu]

theorem liarPicks_iff_acoef {N : ℕ} (t : Strategy 3 (Fin 3) N) (e : ℕ) :
    LiarPicks e t ↔ ∀ j ≤ e, acoef t j = 6 * N.choose j := by
  constructor
  · intro h j hj; rw [acoef_eq_iff]; intro σ ω hu; exact h σ ω (by omega)
  · intro h σ ω hu; exact (acoef_eq_iff t _).1 (h _ hu) σ ω rfl

/-- the success polynomial: `successW p t = (1/6) Σ_{j ≤ N} a_j(t) p^(N-j) q^j` -/
theorem successW_eq_acoef {F : Type*} [Field F] (p : F) {N : ℕ} (t : Strategy 3 (Fin 3) N) :
    successW p t = (1 / 6) * ∑ j ∈ range (N + 1), (acoef t j : F) * (p ^ (N - j) * (1 - p) ^ j) := by
  unfold successW success
  rw [show ((Nat.factorial 3 : ℕ) : F)⁻¹ = 1 / 6 by norm_num [Nat.factorial]]
  congr 1
  have inner : ∀ σ : Ord3, ∀ ω : Fin N → Bool,
      (if WinnerCorrect (t.leafGuess ω) σ then pathProb p σ t ω else 0) =
      ∑ j ∈ range (N + 1), (if WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j then
        (1 : F) else 0) * (p ^ (N - j) * (1 - p) ^ j) := by
    intro σ ω
    obtain ⟨hle, hpp⟩ := pathProb_eq p σ t ω
    have : ∀ j, (if WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j then (1 : F) else 0) *
        (p ^ (N - j) * (1 - p) ^ j) = if t.upsets σ ω = j then
          (if WinnerCorrect (t.leafGuess ω) σ then p ^ (N - j) * (1 - p) ^ j else 0) else 0 := by
      intro j; by_cases h1 : WinnerCorrect (t.leafGuess ω) σ <;> by_cases h2 : t.upsets σ ω = j <;>
        simp [h1, h2]
    simp only [this]
    rw [Finset.sum_ite_eq (range (N + 1)) (t.upsets σ ω)]
    simp only [mem_range, show t.upsets σ ω < N + 1 by omega, ite_true]
    split_ifs <;> simp [hpp]
  simp only [inner]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [acoef]; push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro σ _
  rw [Finset.sum_mul]

/-! ## Coefficients from the strategy multiset -/

lemma stratM_eq_sum {α : Type} : ∀ {n : ℕ} (t : Strategy 3 α n) (w : Wins 3)
    (correct : α → Ord3 → Prop) [∀ g σ, Decidable (correct g σ)],
    stratM correct t w = ∑ ω : Fin n → Bool, leafM correct (t.leafGuess ω) (finWins t w ω) := by
  intro n t
  induction t with
  | leaf g => intro w correct _; simp [stratM, Strategy.leafGuess, finWins]
  | @game n i j h a b iha ihb =>
    intro w correct _
    rw [sum_succ_bool, Finset.sum_add_distrib]
    simp only [stratM, Strategy.leafGuess, finWins, Fin.cons_zero, Fin.tail_cons, ite_true,
      Bool.false_eq_true, ite_false, iha, ihb]

theorem count_stratM {N : ℕ} (t : Strategy 3 (Fin 3) N) (j : ℕ) (hj : j ≤ N) :
    (stratM WinnerCorrect t (fun _ _ => 0)).count (N - j) = acoef t j := by
  rw [stratM_eq_sum, Multiset.count_sum', acoef, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ω _
  rw [leafM, Multiset.count_map, Finset.filter_val, Multiset.filter_filter]
  have : ∀ σ : Ord3, (WinnerCorrect (t.leafGuess ω) σ ∧ N - j = agr σ (finWins t (fun _ _ => 0) ω)) ↔
      (WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j) := by
    intro σ
    obtain ⟨h1, h2⟩ := agr_finWins σ t ω
    rw [h1]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  have this' : ∀ σ : Ord3, (N - j = agr σ (finWins t (fun _ _ => 0) ω) ∧ WinnerCorrect (t.leafGuess ω) σ) ↔
      (WinnerCorrect (t.leafGuess ω) σ ∧ t.upsets σ ω = j) := fun σ => by rw [← this σ]; tauto
  rw [Multiset.filter_congr (fun σ _ => this' σ), ← Finset.filter_val, Finset.card_val,
    Finset.card_filter]

lemma mem_stratM_le {N : ℕ} (t : Strategy 3 (Fin 3) N) (b : ℕ)
    (hb : b ∈ stratM WinnerCorrect t (fun _ _ => 0)) : b ≤ N := by
  rw [stratM_eq_sum] at hb
  obtain ⟨ω, -, hω⟩ := Multiset.mem_sum.1 hb
  rw [leafM] at hω
  obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hω
  rw [(agr_finWins σ t ω).1]; omega

lemma successW_eq_stratM (p : ℝ) (hp1 : p < 1) {N : ℕ} (t : Strategy 3 (Fin 3) N) :
    successW p t = (1 / 6) * ((1 - p) ^ N * evalM (p / (1 - p)) (stratM WinnerCorrect t (fun _ _ => 0))) := by
  rw [successW, success_eq_stratVal, stratVal_eq_stratM WinnerCorrect p hp1]
  have : tot (fun _ _ => 0 : Wins 3) = 0 := by simp [tot]
  rw [this, zero_add]; norm_num [Nat.factorial]

/-- if `M'` has an element of the difference above everything of `M - M'`, then `M < M'` beyond `c` -/
theorem evalM_lt_of_dom_sub {c : ℕ} (hc : 1 ≤ c) {M M' : Multiset ℕ} (hM : Multiset.card M ≤ c)
    (h : Dom (M' - M) (M - M')) (x : ℝ) (hx : (c : ℝ) < x) : evalM x M < evalM x M' := by
  have eA : M - M' + M ∩ M' = M := Multiset.sub_add_inter M M'
  have eB : M' - M + M ∩ M' = M' := by rw [Multiset.inter_comm]; exact Multiset.sub_add_inter M' M
  have cB : Multiset.card (M - M') ≤ c := (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans hM
  have h1 : evalM x M = evalM x (M - M') + evalM x (M ∩ M') := by rw [← evalM_add, eA]
  have h2 : evalM x M' = evalM x (M' - M) + evalM x (M ∩ M') := by rw [← evalM_add, eB]
  have := evalM_lt_of_dom hc hx cB h
  linarith

/-! ## Proposition 6 -/

theorem acoef_eq_of_high {N : ℕ} (t t' : Strategy 3 (Fin 3) N) (x₁ : ℝ)
    (h : ∀ p : ℝ, 0 < p → p < 1 → x₁ < p / (1 - p) → successW p t = successW p t') :
    ∀ j, acoef t j = acoef t' j := by
  set c := 2 * 2 ^ N
  have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (by positivity)
  have c1 := card_stratM WinnerCorrect 2 (fun g => (card_winner3 g).le) t (fun _ _ => 0)
  have c2 := card_stratM WinnerCorrect 2 (fun g => (card_winner3 g).le) t' (fun _ _ => 0)
  have heq : stratM WinnerCorrect t (fun _ _ => 0) = stratM WinnerCorrect t' (fun _ _ => 0) := by
    set x := max x₁ (c : ℝ) + 1
    have hx0 : 0 < x := by have : (0 : ℝ) ≤ c := by positivity
                           have := le_max_right x₁ (c : ℝ); linarith
    have hxc : (c : ℝ) < x := by have := le_max_right x₁ (c : ℝ); linarith
    have hx1 : x₁ < x := by have := le_max_left x₁ (c : ℝ); linarith
    set p := x / (1 + x)
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hodds : p / (1 - p) = x := by
      have h1x : (1 + x) ≠ 0 := by positivity
      have hpe : p * (1 + x) = x := by simp only [p]; field_simp
      have hq : 1 - p = 1 / (1 + x) := by rw [eq_div_iff h1x]; linarith
      rw [hq, div_div_eq_mul_div, div_one, hpe]
    have hs := h p hp0 hp1 (by rw [hodds]; exact hx1)
    rw [successW_eq_stratM p hp1, successW_eq_stratM p hp1, hodds] at hs
    have hq : 0 < (1 - p) ^ N := by have : 0 < 1 - p := by linarith
                                    positivity
    have hev : evalM x (stratM WinnerCorrect t (fun _ _ => 0)) =
        evalM x (stratM WinnerCorrect t' (fun _ _ => 0)) := by
      have := hs; field_simp at this; nlinarith [this]
    rcases cmp_const hc c1 c2 with e | e | e
    · exact e
    · exact absurd hev (ne_of_lt (e x hxc))
    · exact absurd hev.symm (ne_of_lt (e x hxc))
  intro j
  by_cases hj : j ≤ N
  · rw [← count_stratM t j hj, ← count_stratM t' j hj, heq]
  · have z : ∀ t'' : Strategy 3 (Fin 3) N, acoef t'' j = 0 := by
      intro t''
      have := acoef_le t'' j
      rw [Nat.choose_eq_zero_of_lt (by omega)] at this; omega
    rw [z t, z t']

/-- **Proposition 6 (T2), formalized.** For `N ≥ 2` and `e = ⌊(N-2)/3⌋`: some strategy `t` is optimal
for every `p ∈ (0,1)` with `p/q > 2^(N+1)` (the piece of `P_W(3,N)` next to `p = 1`, where
`P_W(3,N) = (1/6) Σ_j a_j p^(N-j) q^j`), every strategy optimal for all `p` with `p/q` beyond some
`x₁` has the same coefficients, and `a_j = 6·C(N,j)` for every `j ≤ e` while `a_(e+1) < 6·C(N,e+1)`. -/
theorem w3_prop6 (N : ℕ) (hN : 2 ≤ N) :
    ∃ t : Strategy 3 (Fin 3) N,
      (∀ p : ℝ, 0 < p → p < 1 → (2 : ℝ) ^ (N + 1) < p / (1 - p) → IsOptimalW p 3 N (successW p t)) ∧
      (∀ p : ℝ, successW p t =
        (1 / 6) * ∑ j ∈ range (N + 1), (acoef t j : ℝ) * (p ^ (N - j) * (1 - p) ^ j)) ∧
      (∀ (t' : Strategy 3 (Fin 3) N) (x₁ : ℝ), (∀ p : ℝ, 0 < p → p < 1 → x₁ < p / (1 - p) →
          IsOptimalW p 3 N (successW p t')) → ∀ j, acoef t' j = acoef t j) ∧
      (∀ j ≤ (N - 2) / 3, acoef t j = 6 * N.choose j) ∧
      acoef t ((N - 2) / 3 + 1) < 6 * N.choose ((N - 2) / 3 + 1) := by
  obtain ⟨t, M, hMc, hM, hopt⟩ := w3_high_odds N
  set e := (N - 2) / 3 with he
  have hopt' : ∀ p : ℝ, 0 < p → p < 1 → (2 : ℝ) ^ (N + 1) < p / (1 - p) →
      IsOptimalW p 3 N (successW p t) := fun p a b c => (hopt p a b c).1
  -- uniqueness of the coefficients among strategies optimal near `p = 1`
  have uniq : ∀ (t' : Strategy 3 (Fin 3) N) (x₁ : ℝ), (∀ p : ℝ, 0 < p → p < 1 → x₁ < p / (1 - p) →
      IsOptimalW p 3 N (successW p t')) → ∀ j, acoef t' j = acoef t j := by
    intro t' x₁ h'
    apply acoef_eq_of_high t' t (max x₁ (2 ^ (N + 1)))
    intro p hp0 hp1 hx
    have a1 := h' p hp0 hp1 (lt_of_le_of_lt (le_max_left _ _) hx)
    have a2 := hopt' p hp0 hp1 (lt_of_le_of_lt (le_max_right _ _) hx)
    exact le_antisymm (a2.1 t') (a1.1 t)
  have hfirst : ∀ j ≤ e, acoef t j = 6 * N.choose j := by
    -- lexicographic maximality against the liar strategy
    by_contra hcon
    push Not at hcon
    have hex : ∃ j, j ≤ e ∧ acoef t j ≠ 6 * N.choose j := hcon
    set j0 := Nat.find hex with hj0
    obtain ⟨hj0e, hj0ne⟩ := Nat.find_spec hex
    have hmin : ∀ j < j0, j ≤ e → acoef t j = 6 * N.choose j := by
      intro j hj hje
      by_contra hc; exact Nat.find_min hex hj ⟨hje, hc⟩
    have hlt0 : acoef t j0 < 6 * N.choose j0 := lt_of_le_of_ne (acoef_le t j0) hj0ne
    set u := ub e N ⟨0, 0, 0⟩
    have hu : LiarPicks e u := ub_picks e N (by omega)
    have hua := (liarPicks_iff_acoef u e).1 hu
    set Mu := stratM WinnerCorrect u (fun _ _ => 0)
    set Mt := stratM WinnerCorrect t (fun _ _ => 0)
    have hdom : Dom (Mu - Mt) (Mt - Mu) := by
      refine ⟨N - j0, ?_, ?_⟩
      · rw [← Multiset.count_pos, Multiset.count_sub, count_stratM u j0 (by omega),
          count_stratM t j0 (by omega), hua j0 hj0e]
        omega
      · intro b hb
        rw [← Multiset.count_pos, Multiset.count_sub] at hb
        have hbN : b ≤ N := by
          have : 0 < Mt.count b := by omega
          exact mem_stratM_le t b (Multiset.count_pos.1 this)
        by_contra hge; push Not at hge
        have hjle : N - b ≤ j0 := by omega
        have e1 : b = N - (N - b) := by omega
        rw [e1, count_stratM t (N - b) (by omega), count_stratM u (N - b) (by omega),
          hua (N - b) (by omega)] at hb
        have := acoef_le t (N - b)
        omega
    have c1 := card_stratM WinnerCorrect 2 (fun g => (card_winner3 g).le) t (fun _ _ => 0)
    -- evaluate at `x = 2^(N+1) + 1`
    set x : ℝ := 2 ^ (N + 1) + 1
    set p := x / (1 + x)
    have hx0 : 0 < x := by positivity
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hodds : p / (1 - p) = x := by
      have h1x : (1 + x) ≠ 0 := by positivity
      have hpe : p * (1 + x) = x := by simp only [p]; field_simp
      have hq : 1 - p = 1 / (1 + x) := by rw [eq_div_iff h1x]; linarith
      rw [hq, div_div_eq_mul_div, div_one, hpe]
    have hlt := evalM_lt_of_dom_sub (Nat.one_le_iff_ne_zero.2 (by positivity)) c1 hdom x
      (by have : ((2 * 2 ^ N : ℕ) : ℝ) = 2 ^ (N + 1) := by push_cast; ring
          rw [this]; linarith)
    have hge := (hopt' p hp0 hp1 (by rw [hodds]; linarith)).1 u
    change successW p u ≤ successW p t at hge
    rw [successW_eq_stratM p hp1, successW_eq_stratM p hp1, hodds] at hge
    have hq : 0 < (1 - p) ^ N := by have : 0 < 1 - p := by linarith
                                    positivity
    nlinarith
  refine ⟨t, hopt', fun p => successW_eq_acoef p t, uniq, hfirst, ?_⟩
  · -- `a_(e+1) = 6 C(N, e+1)` would pick against `e + 1` lies
    by_contra hcon
    have heq : acoef t (e + 1) = 6 * N.choose (e + 1) := le_antisymm (acoef_le t _) (by omega)
    have hall : ∀ j ≤ e + 1, acoef t j = 6 * N.choose j := by
      intro j hj
      rcases (by omega : j ≤ e ∨ j = e + 1) with h | h
      · exact hfirst j h
      · rw [h]; exact heq
    exact not_picks_of_le (e + 1) N (by omega) t ((liarPicks_iff_acoef t (e + 1)).2 hall)

end MM33P2
