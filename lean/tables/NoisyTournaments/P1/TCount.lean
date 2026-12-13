import NoisyTournaments.P1.Count

/-!
# Agent P1: profile polynomials in the basis `t = w - 1` (dominance for every `p`)

With `w = p/(1-p)` and `t = w - 1 ≥ 0` (for `p ≥ 1/2`), the value of a ranking strategy is
`netStratVal p t d = (1-p)^M · Σ_k tcoef_k · t^k`, `tcoef_k = Σ_ω C(M - u(ω), k)`,
`M = posPart d + n`. Componentwise domination of the `tcoef` vectors implies domination at every
`p ∈ [1/2, 1]`; it is strictly weaker than domination of the cumulative upset profile, and holds
for K = 4, N = 19 where the cumulative profile is not simultaneously dominated.
-/

namespace NoisyTournament.P1

open Finset NoisyTournament

variable {K : ℕ}

/-- `k`-th coefficient of `Σ_ω (1+t)^(M - u(ω))`. -/
def tcoef {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (k : ℕ) : ℕ :=
  ∑ ω : Fin n → Bool, Nat.choose (posPart d + n - upath t d ω) k

/-- Multiplication by `(1+t)^c` (`c ∈ {0,1}`), coefficient `k`. -/
def trans (c : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := if c = 0 then f k else f k + (if 1 ≤ k then f (k - 1) else 0)

lemma trans_mono {c : ℕ} {f g : ℕ → ℕ} (h : ∀ k, f k ≤ g k) (k : ℕ) : trans c f k ≤ trans c g k := by
  unfold trans
  split_ifs
  · exact h k
  · exact add_le_add (h k) (h _)
  · simpa using h k

lemma trans_congr {c E : ℕ} {f g : ℕ → ℕ} (h : ∀ k < E, f k = g k) {k : ℕ} (hk : k < E) :
    trans c f k = trans c g k := by
  unfold trans
  split_ifs
  · exact h k hk
  · rw [h k hk, h (k - 1) (by omega)]
  · rw [h k hk]

section Value

variable {F : Type*} [Field F]

lemma one_add_pow_eq (s : F) (m M : ℕ) (hm : m ≤ M) :
    (1 + s) ^ m = ∑ k ∈ range (M + 1), (Nat.choose m k : F) * s ^ k := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  rw [← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ M + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Ico (m + 1) (M + 1)) (fun k hk => by
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega)]; simp), add_zero]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- **`t`-basis form of the value**: for `p ≠ 1`, with `s = p/(1-p) - 1`,
`netStratVal p t d = (1-p)^M Σ_{k ≤ M} tcoef_k s^k`. -/
theorem netStratVal_eq_tcoef (p : F) (hp1 : (1 : F) - p ≠ 0) {n : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d) :
    netStratVal RankCorrect p t d = (1 - p) ^ (posPart d + n) *
      ∑ k ∈ range (posPart d + n + 1), (tcoef t d k : F) * (p / (1 - p) - 1) ^ k := by
  rw [netStratVal_eq_sum_upath p t d hd]
  have h : ∀ ω : Fin n → Bool, p ^ (posPart d + n - upath t d ω) * (1 - p) ^ upath t d ω
      = (1 - p) ^ (posPart d + n) * ∑ k ∈ range (posPart d + n + 1),
          (Nat.choose (posPart d + n - upath t d ω) k : F) * (p / (1 - p) - 1) ^ k := by
    intro ω
    have hu := upath_le t d hd ω
    rw [← one_add_pow_eq _ _ _ (Nat.sub_le _ _)]
    rw [show (1 : F) + (p / (1 - p) - 1) = p / (1 - p) by ring, div_pow]
    rw [show posPart d + n = (posPart d + n - upath t d ω) + upath t d ω by omega, pow_add]
    rw [show posPart d + n - upath t d ω + upath t d ω - upath t d ω = posPart d + n - upath t d ω by omega]
    have : (1 - p) ^ (posPart d + n - upath t d ω) ≠ 0 := pow_ne_zero _ hp1
    field_simp
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [tcoef]
  push_cast
  rw [Finset.sum_mul]

/-- At `p = 1` the value is the top coefficient (the number of paths with no upset). -/
theorem netStratVal_one_eq_tcoef {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K)
    (hd : Antisymm d) :
    netStratVal RankCorrect (1 : F) t d = (tcoef t d (posPart d + n) : F) := by
  rw [netStratVal_eq_sum_upath (1 : F) t d hd, tcoef]
  push_cast
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have hu := upath_le t d hd ω
  by_cases h0 : upath t d ω = 0
  · rw [h0]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp [sub_self, zero_pow h0]

end Value

section Dominance

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Dominance in the `t` basis**, every `p ∈ [1/2, 1]`. -/
theorem netStratVal_le_of_tcoef {p : F} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (t t' : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d)
    (h : ∀ k ≤ posPart d + n, tcoef t d k ≤ tcoef t' d k) :
    netStratVal RankCorrect p t d ≤ netStratVal RankCorrect p t' d := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · rw [netStratVal_one_eq_tcoef t d hd, netStratVal_one_eq_tcoef t' d hd]
    exact_mod_cast h _ le_rfl
  · have hq : 0 < 1 - p := by linarith
    rw [netStratVal_eq_tcoef p hq.ne' t d hd, netStratVal_eq_tcoef p hq.ne' t' d hd]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k hk => ?_)) (by positivity)
    have hs : 0 ≤ p / (1 - p) - 1 := by rw [sub_nonneg, le_div_iff₀ hq]; linarith
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h k (by simp at hk; omega)) (by positivity)

end Dominance

/-! ## Recursion -/

lemma tcoef_leaf (g : Equiv.Perm (Fin K)) (d : Net K) (k : ℕ) :
    tcoef (Strategy.leaf (K := K) g) d k = Nat.choose (agree g d) k := by
  unfold tcoef
  rw [Fintype.sum_unique]
  simp only [upath, add_zero]
  congr 1
  have := agree_add_disagree g d; omega

lemma choose_succ_sum (m k : ℕ) :
    Nat.choose (m + 1) k = Nat.choose m k + (if 1 ≤ k then Nat.choose m (k - 1) else 0) := by
  rcases k with _ | k
  · simp
  · simp only [Nat.choose_succ_succ, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
    ring

lemma tcoef_game {n : ℕ} (i j : Fin K) (hij : i ≠ j) (s t : Strategy K (Equiv.Perm (Fin K)) n)
    (d : Net K) (hd : Antisymm d) (k : ℕ) :
    tcoef (Strategy.game i j hij s t) d k
      = trans (cnc d i j) (tcoef s (addNet d i j)) k + trans (cnc d j i) (tcoef t (addNet d j i)) k := by
  simp only [tcoef]
  rw [sum_succ_bool]
  simp only [upath, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false,
    Finset.sum_add_distrib]
  have p1 := posPart_addNet hd hij
  have p2 := posPart_addNet hd (Ne.symm hij)
  have hji := hd i j
  have b1 := fun ω => upath_le s _ (antisymm_addNet hd hij) ω
  have b2 := fun ω => upath_le t _ (antisymm_addNet hd (Ne.symm hij)) ω
  have tc : ∀ (M M1 u : ℕ), M = M1 + 2 → u ≤ M1 →
      Nat.choose (M - (1 + u)) k = Nat.choose (M1 - u) k + (if 1 ≤ k then Nat.choose (M1 - u) (k - 1) else 0) := by
    intro M M1 u hM hu
    rw [show M - (1 + u) = (M1 - u) + 1 by omega, choose_succ_sum]
  have tn : ∀ (M M1 u : ℕ), M = M1 → Nat.choose (M - (0 + u)) k = Nat.choose (M1 - u) k := by
    intro M M1 u hM; subst hM; simp
  simp only [cnc, trans]
  by_cases hneg : d i j < 0
  · have hpos : ¬ d j i < 0 := by omega
    simp only [hneg, hpos, if_true, if_false] at p1 p2 ⊢
    simp only [one_ne_zero, if_false, if_true]
    congr 1
    · rw [Finset.sum_congr rfl (fun ω _ => tc _ _ _ (by omega) (b1 ω)), Finset.sum_add_distrib]
      unfold tcoef
      congr 1
      split_ifs <;> simp
    · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))
  · by_cases hz : d j i < 0
    · simp only [hneg, hz, if_true, if_false] at p1 p2 ⊢
      simp only [one_ne_zero, if_false, if_true]
      congr 1
      · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))
      · rw [Finset.sum_congr rfl (fun ω _ => tc _ _ _ (by omega) (b2 ω)), Finset.sum_add_distrib]
        unfold tcoef
        congr 1
        split_ifs <;> simp
    · simp only [hneg, hz, if_false] at p1 p2 ⊢
      simp only [if_true]
      congr 1
      · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))
      · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))

/-! ## Max-coefficient DP and simultaneous domination -/

/-- Max over strategies of the `k`-th `t`-coefficient. -/
def tmaxDP : ℕ → Net K → ℕ → ℕ
  | 0, d, k => univ.sup (fun τ : Equiv.Perm (Fin K) => Nat.choose (agree τ d) k)
  | r + 1, d, k => (pairs K).sup (fun x => trans (cnc d x.1 x.2) (tmaxDP r (addNet d x.1 x.2)) k
      + trans (cnc d x.2 x.1) (tmaxDP r (addNet d x.2 x.1)) k)

/-- Coefficients of the best continuation that starts with game `x`. -/
def tterm (r : ℕ) (d : Net K) (x : Fin K × Fin K) (k : ℕ) : ℕ :=
  trans (cnc d x.1 x.2) (tmaxDP r (addNet d x.1 x.2)) k + trans (cnc d x.2 x.1) (tmaxDP r (addNet d x.2 x.1)) k

lemma tterm_swap (r : ℕ) (d : Net K) (i j : Fin K) (k : ℕ) : tterm r d (j, i) k = tterm r d (i, j) k := by
  simp only [tterm]; ring

theorem tcoef_le_tmaxDP {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d)
    (k : ℕ) : tcoef t d k ≤ tmaxDP n d k := by
  induction t generalizing d k with
  | leaf g =>
    rw [tcoef_leaf]
    exact Finset.le_sup (f := fun τ : Equiv.Perm (Fin K) => Nat.choose (agree τ d) k) (mem_univ g)
  | @game n i j hij s t ihs iht =>
    rw [tcoef_game i j hij s t d hd]
    refine le_trans (add_le_add (trans_mono (fun k' => ihs _ (antisymm_addNet hd hij) k') k)
      (trans_mono (fun k' => iht _ (antisymm_addNet hd (Ne.symm hij)) k') k)) ?_
    exact Finset.le_sup (f := fun x : Fin K × Fin K => trans (cnc d x.1 x.2) (tmaxDP n (addNet d x.1 x.2)) k
      + trans (cnc d x.2 x.1) (tmaxDP n (addNet d x.2 x.1)) k) (show (i, j) ∈ pairs K from mem_pairs.2 hij)

/-- Simultaneous domination in the `t` basis. -/
def tsdDP (E : ℕ) : ℕ → Net K → Prop
  | 0, _ => True
  | r + 1, d => ∃ x ∈ pairs K, tsdDP E r (addNet d x.1 x.2) ∧ tsdDP E r (addNet d x.2 x.1) ∧
      ∀ k < E, tterm r d x k = tmaxDP (r + 1) d k

theorem exists_tcoef_eq_of_tsdDP (hK : 2 ≤ K) (E : ℕ) :
    ∀ (r : ℕ) (d : Net K), Antisymm d → tsdDP E r d →
      ∃ t : Strategy K (Equiv.Perm (Fin K)) r, ∀ k < E, tcoef t d k = tmaxDP r d k := by
  intro r
  induction r with
  | zero =>
    intro d _ _
    obtain ⟨τ, -, hτ⟩ := Finset.exists_max_image univ (fun σ : Equiv.Perm (Fin K) => agree σ d)
      univ_nonempty
    refine ⟨.leaf τ, fun k _ => ?_⟩
    rw [tcoef_leaf]
    apply le_antisymm
    · exact Finset.le_sup (f := fun σ : Equiv.Perm (Fin K) => Nat.choose (agree σ d) k) (mem_univ τ)
    · exact Finset.sup_le (fun σ _ => Nat.choose_le_choose k (hτ σ (mem_univ σ)))
  | succ r ih =>
    intro d hd hsd
    obtain ⟨x, hx, h1, h2, heq⟩ := hsd
    have hx' : x.1 ≠ x.2 := mem_pairs.1 hx
    obtain ⟨ta, hta⟩ := ih _ (antisymm_addNet hd hx') h1
    obtain ⟨tb, htb⟩ := ih _ (antisymm_addNet hd (Ne.symm hx')) h2
    refine ⟨.game x.1 x.2 hx' ta tb, fun k hk => ?_⟩
    rw [tcoef_game _ _ hx' _ _ d hd, ← heq k hk, tterm, trans_congr hta hk, trans_congr htb hk]

/-! ## Relabelling invariance -/

theorem tmaxDP_relabel (π : Equiv.Perm (Fin K)) (r : ℕ) :
    ∀ (d : Net K) (k : ℕ), tmaxDP r (relabel π d) k = tmaxDP r d k := by
  induction r with
  | zero =>
    intro d k
    simp only [tmaxDP, agree_relabel]
    exact sup_reindex (fun τ : Equiv.Perm (Fin K) => Nat.choose (agree τ d) k)
      (Equiv.mulRight π.symm) (by simp)
  | succ r ih =>
    intro d k
    have ih' : ∀ d', tmaxDP r (relabel π d') = tmaxDP r d' := fun d' => funext (ih d')
    simp only [tmaxDP, addNet_relabel, ih', cnc_relabel]
    let f : Fin K × Fin K → ℕ := fun x => trans (cnc d x.1 x.2) (tmaxDP r (addNet d x.1 x.2)) k
      + trans (cnc d x.2 x.1) (tmaxDP r (addNet d x.2 x.1)) k
    exact sup_reindex f (Equiv.prodCongr π π) (fun x => by simp [mem_pairs, π.injective.eq_iff])

lemma tterm_relabel (π : Equiv.Perm (Fin K)) (r : ℕ) (d : Net K) (x : Fin K × Fin K) (k : ℕ) :
    tterm r (relabel π d) x k = tterm r d (π x.1, π x.2) k := by
  have ih' : ∀ d', tmaxDP r (relabel π d') = tmaxDP r d' := fun d' => funext (tmaxDP_relabel π r d')
  simp only [tterm, addNet_relabel, ih', cnc_relabel]

theorem tsdDP_relabel (E : ℕ) (π : Equiv.Perm (Fin K)) (r : ℕ) :
    ∀ d : Net K, tsdDP E r (relabel π d) ↔ tsdDP E r d := by
  induction r with
  | zero => intro d; exact Iff.rfl
  | succ r ih =>
    intro d
    simp only [tsdDP, addNet_relabel, ih, tterm_relabel, tmaxDP_relabel]
    constructor
    · rintro ⟨x, hx, h1, h2, h3⟩
      exact ⟨(π x.1, π x.2), by simpa [mem_pairs, π.injective.eq_iff] using hx, h1, h2, h3⟩
    · rintro ⟨x, hx, h1, h2, h3⟩
      refine ⟨(π.symm x.1, π.symm x.2), by simpa [mem_pairs] using hx, ?_⟩
      simpa using ⟨h1, h2, h3⟩

/-! ## Uniform optimality -/

/-- **Uniform optimality from `t`-basis simultaneous domination**: one horizon-`N` strategy is
optimal at every `p ∈ [1/2, 1]`. -/
theorem uniform_of_tsdDP {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hK : 2 ≤ K) (N E : ℕ) (hE : N + 1 ≤ E) (h : tsdDP E N (fun _ _ => 0 : Net K)) :
    ∃ t : Strategy K (Equiv.Perm (Fin K)) N, ∀ p : F, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  have h0 : Antisymm (fun _ _ => 0 : Net K) := fun a b => by simp
  obtain ⟨t, ht⟩ := exists_tcoef_eq_of_tsdDP hK E N _ h0 h
  refine ⟨t, fun p hp hp1 t' => ?_⟩
  have hs : ∀ t'' : Strategy K (Equiv.Perm (Fin K)) N, successR p t''
      = ((K.factorial : ℕ) : F)⁻¹ * netStratVal RankCorrect p t'' (fun _ _ => 0) := by
    intro t''
    unfold successR
    rw [success_eq_stratVal, stratVal_eq_netStratVal _ _ t'' _ (fun _ => rfl), minCount_zero,
      netOf_zero, pow_zero, one_mul]
  rw [hs, hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz : posPart (fun _ _ => (0 : ℤ) : Net K) = 0 := by simp [posPart]
  refine netStratVal_le_of_tcoef hp hp1 t' t _ h0 (fun k hk => ?_)
  rw [hz, zero_add] at hk
  rw [ht k (by omega)]
  exact tcoef_le_tmaxDP t' _ h0 k

end NoisyTournament.P1
