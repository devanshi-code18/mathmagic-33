import NoisyTournaments.P1.GenP

/-!
# Agent P1: upset-count profiles and dominance for every `p` (ranking)

For a ranking strategy `t` of depth `n` started at an antisymmetric net state `d`:
* `upath t d ω` = cancellations along the path `ω` + disagreements of the leaf guess with the
  final state ("upsets of the path");
* `netStratVal_eq_sum_upath`: `netStratVal p t d = Σ_ω p^{M - u(ω)} (1-p)^{u(ω)}`,
  `M = posPart d + n`;
* `cumv t d e` = number of paths with at most `e` upsets;
* `netStratVal_le_of_cumv` / `netStratVal_lt_of_cumv`: if `cumv t d e ≤ cumv t' d e` for all
  `e < M` then `t'` is at least as good as `t` for every `p ∈ [1/2, 1]` (strictly better for
  every `p ∈ (1/2, 1)` if some inequality is strict);
* `cmaxDP r d e` = max over strategies of `cumv`, with `cumv_le_cmaxDP`;
* `sdDP E r d` (simultaneous domination): some strategy attains `cmaxDP r d e` for all `e < E`
  at once (`exists_cumv_eq_of_sdDP`);
* relabelling invariance of `cmaxDP` and `sdDP`.
-/

namespace NoisyTournament.P1

open Finset NoisyTournament

variable {K : ℕ}

/-- Cancellation indicator: 1 if a win of `i` over `j` reduces `|d i j|`. -/
def cnc (d : Net K) (i j : Fin K) : ℕ := if d i j < 0 then 1 else 0

/-- Upsets of path `ω` of `t` started at `d`: cancellations along the path plus disagreements of
the leaf guess with the final net state. -/
def upath : {n : ℕ} → Strategy K (Equiv.Perm (Fin K)) n → Net K → (Fin n → Bool) → ℕ
  | _, .leaf g, d, _ => disagree g d
  | _, .game i j _ s t, d, ω =>
      if ω 0 then cnc d i j + upath s (addNet d i j) (Fin.tail ω)
      else cnc d j i + upath t (addNet d j i) (Fin.tail ω)

lemma disagree_le_posPart (σ : Equiv.Perm (Fin K)) (d : Net K) : disagree σ d ≤ posPart d := by
  have := agree_add_disagree σ d; omega

lemma upath_le {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d)
    (ω : Fin n → Bool) : upath t d ω ≤ posPart d + n := by
  induction t generalizing d with
  | leaf g => simpa [upath] using disagree_le_posPart g d
  | @game n i j hij s t ihs iht =>
    have p1 := posPart_addNet hd hij
    have p2 := posPart_addNet hd (Ne.symm hij)
    have hji := hd i j
    have h1 := ihs _ (antisymm_addNet hd hij) (Fin.tail ω)
    have h2 := iht _ (antisymm_addNet hd (Ne.symm hij)) (Fin.tail ω)
    simp only [upath, cnc]
    split_ifs at p1 p2 ⊢ <;> omega

section Value

variable {F : Type*} [Field F]

lemma netLik_eq_pow (p : F) (σ : Equiv.Perm (Fin K)) (d : Net K) :
    netLik p σ d = p ^ agree σ d * (1 - p) ^ disagree σ d := by
  have h : ∀ x y, winProb p σ x y ^ (d x y).toNat
      = p ^ (if Better σ x y then (d x y).toNat else 0)
          * (1 - p) ^ (if Better σ x y then 0 else (d x y).toNat) := by
    intro x y
    simp only [winProb]
    split_ifs <;> simp
  simp only [netLik, h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, agree, disagree]

/-- **Path-sum form of the value**: `netStratVal p t d = Σ_ω p^{M - u(ω)} (1-p)^{u(ω)}`. -/
theorem netStratVal_eq_sum_upath (p : F) {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n)
    (d : Net K) (hd : Antisymm d) :
    netStratVal RankCorrect p t d
      = ∑ ω : Fin n → Bool, p ^ (posPart d + n - upath t d ω) * (1 - p) ^ upath t d ω := by
  induction t generalizing d with
  | leaf g =>
    rw [netStratVal_leaf_R, netLik_eq_pow, Fintype.sum_unique]
    simp only [upath, add_zero]
    congr 2
    have := agree_add_disagree g d; omega
  | @game n i j hij s t ihs iht =>
    simp only [netStratVal]
    rw [ihs _ (antisymm_addNet hd hij), iht _ (antisymm_addNet hd (Ne.symm hij)), sum_succ_bool]
    simp only [upath, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false,
      Finset.sum_add_distrib, Finset.mul_sum]
    have p1 := posPart_addNet hd hij
    have p2 := posPart_addNet hd (Ne.symm hij)
    have hji := hd i j
    have b1 := fun ω => upath_le s _ (antisymm_addNet hd hij) ω
    have b2 := fun ω => upath_le t _ (antisymm_addNet hd (Ne.symm hij)) ω
    have tc : ∀ (M M1 u : ℕ), M = M1 + 2 → u ≤ M1 →
        p * (1 - p) * (p ^ (M1 - u) * (1 - p) ^ u) = p ^ (M - (1 + u)) * (1 - p) ^ (1 + u) := by
      intro M M1 u hM hu
      rw [show M - (1 + u) = M1 - u + 1 by omega]; ring
    have tn : ∀ (M M1 u : ℕ), M = M1 → 1 * (p ^ (M1 - u) * (1 - p) ^ u) = p ^ (M - (0 + u)) * (1 - p) ^ (0 + u) := by
      intro M M1 u hM; subst hM; simp
    simp only [cnc]
    by_cases hneg : d i j < 0
    · have hpos : ¬ d j i < 0 := by omega
      simp only [hneg, hpos, if_true, if_false] at p1 p2 ⊢
      congr 1
      · exact Finset.sum_congr rfl (fun ω _ => tc _ _ _ (by omega) (b1 ω))
      · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))
    · by_cases hz : d j i < 0
      · simp only [hneg, hz, if_true, if_false] at p1 p2 ⊢
        congr 1
        · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))
        · exact Finset.sum_congr rfl (fun ω _ => tc _ _ _ (by omega) (b2 ω))
      · simp only [hneg, hz, if_false] at p1 p2 ⊢
        congr 1
        · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))
        · exact Finset.sum_congr rfl (fun ω _ => tn _ _ _ (by omega))

end Value

/-! ## Cumulative profiles -/

/-- Number of paths with at most `e` upsets. -/
def cumv {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (e : ℕ) : ℕ :=
  ∑ ω : Fin n → Bool, if upath t d ω ≤ e then 1 else 0

/-- Shift by `c` upsets. -/
def shiftC (c : ℕ) (f : ℕ → ℕ) (e : ℕ) : ℕ := if c ≤ e then f (e - c) else 0

lemma shiftC_mono {c : ℕ} {f g : ℕ → ℕ} (h : ∀ e, f e ≤ g e) (e : ℕ) : shiftC c f e ≤ shiftC c g e := by
  unfold shiftC; split_ifs <;> simp [h]

lemma shiftC_congr {c E : ℕ} {f g : ℕ → ℕ} (h : ∀ e < E, f e = g e) {e : ℕ} (he : e < E) :
    shiftC c f e = shiftC c g e := by
  unfold shiftC; split_ifs
  · exact h _ (by omega)
  · rfl

lemma cumv_leaf (g : Equiv.Perm (Fin K)) (d : Net K) (e : ℕ) :
    cumv (Strategy.leaf (K := K) g) d e = if disagree g d ≤ e then 1 else 0 := by
  unfold cumv; rw [Fintype.sum_unique]; rfl

lemma sum_shift_aux {n : ℕ} (c e : ℕ) (u : (Fin n → Bool) → ℕ) :
    (∑ ω : Fin n → Bool, if c + u ω ≤ e then 1 else 0)
      = shiftC c (fun e' => ∑ ω : Fin n → Bool, if u ω ≤ e' then 1 else 0) e := by
  unfold shiftC
  split_ifs with hc
  · exact Finset.sum_congr rfl (fun ω _ => if_congr (by omega) rfl rfl)
  · exact Finset.sum_eq_zero (fun ω _ => if_neg (by omega))

lemma cumv_game {n : ℕ} (i j : Fin K) (hij : i ≠ j) (s t : Strategy K (Equiv.Perm (Fin K)) n)
    (d : Net K) (e : ℕ) :
    cumv (Strategy.game i j hij s t) d e
      = shiftC (cnc d i j) (cumv s (addNet d i j)) e + shiftC (cnc d j i) (cumv t (addNet d j i)) e := by
  simp only [cumv]
  rw [sum_succ_bool]
  simp only [upath, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false,
    Finset.sum_add_distrib]
  rw [sum_shift_aux, sum_shift_aux]
  rfl

/-! ## Layer-cake form and dominance -/

section Dominance

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma layer (f : ℕ → F) (u : ℕ) : ∀ k : ℕ,
    f u = f (u + k) + ∑ e ∈ range (u + k), (if u ≤ e then f e - f (e + 1) else 0) := by
  intro k
  induction k with
  | zero =>
    rw [add_zero, Finset.sum_eq_zero (fun e he => if_neg (by simp at he; omega)), add_zero]
  | succ k ih =>
    rw [ih, show u + (k + 1) = (u + k) + 1 by ring, Finset.sum_range_succ, if_pos (by omega)]
    ring

lemma layer' (f : ℕ → F) {u M : ℕ} (hu : u ≤ M) :
    f u = f M + ∑ e ∈ range M, (if u ≤ e then f e - f (e + 1) else 0) := by
  have := layer f u (M - u)
  rwa [show u + (M - u) = M by omega] at this

/-- Weight of a path with `e` upsets. -/
def wgt (p : F) (M e : ℕ) : F := p ^ (M - e) * (1 - p) ^ e

lemma wgt_sub (p : F) {M e : ℕ} (he : e < M) :
    wgt p M e - wgt p M (e + 1) = p ^ (M - e - 1) * (1 - p) ^ e * (p - (1 - p)) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = e + 1 + k := ⟨M - e - 1, by omega⟩
  simp only [wgt]
  rw [show e + 1 + k - e = k + 1 by omega, show e + 1 + k - (e + 1) = k by omega,
    show k + 1 - 1 = k by omega]
  ring

/-- **Layer-cake form of the value.** -/
theorem netStratVal_eq_layer (p : F) {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K)
    (hd : Antisymm d) :
    netStratVal RankCorrect p t d
      = (Fintype.card (Fin n → Bool) : F) * wgt p (posPart d + n) (posPart d + n)
        + ∑ e ∈ range (posPart d + n),
            (wgt p (posPart d + n) e - wgt p (posPart d + n) (e + 1)) * (cumv t d e : F) := by
  rw [netStratVal_eq_sum_upath p t d hd]
  have h : ∀ ω : Fin n → Bool, p ^ (posPart d + n - upath t d ω) * (1 - p) ^ upath t d ω
      = wgt p (posPart d + n) (posPart d + n) + ∑ e ∈ range (posPart d + n),
          (if upath t d ω ≤ e then wgt p (posPart d + n) e - wgt p (posPart d + n) (e + 1) else 0) :=
    fun ω => layer' (wgt p (posPart d + n)) (upath_le t d hd ω)
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [cumv]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  split_ifs <;> simp

/-- **Dominance (weak), every `p ∈ [1/2, 1]`.** -/
theorem netStratVal_le_of_cumv {p : F} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (t t' : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d)
    (h : ∀ e < posPart d + n, cumv t d e ≤ cumv t' d e) :
    netStratVal RankCorrect p t d ≤ netStratVal RankCorrect p t' d := by
  rw [netStratVal_eq_layer p t d hd, netStratVal_eq_layer p t' d hd]
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum (fun e he => ?_)
  have he' : e < posPart d + n := Finset.mem_range.1 he
  rw [wgt_sub p he']
  have hq : 0 ≤ 1 - p := by linarith
  have hpq : 0 ≤ p - (1 - p) := by linarith
  have hp0 : 0 ≤ p := by linarith
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h e he') (by positivity)

/-- **Dominance (strict), every `p ∈ (1/2, 1)`.** -/
theorem netStratVal_lt_of_cumv {p : F} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ}
    (t t' : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d)
    (h : ∀ e < posPart d + n, cumv t d e ≤ cumv t' d e)
    (hs : ∃ e < posPart d + n, cumv t d e < cumv t' d e) :
    netStratVal RankCorrect p t d < netStratVal RankCorrect p t' d := by
  rw [netStratVal_eq_layer p t d hd, netStratVal_eq_layer p t' d hd]
  have hq : 0 < 1 - p := by linarith
  have hpq : 0 < p - (1 - p) := by linarith
  have hp0 : 0 < p := by linarith
  refine add_lt_add_of_le_of_lt le_rfl ?_
  refine Finset.sum_lt_sum (fun e he => ?_) ?_
  · have he' : e < posPart d + n := Finset.mem_range.1 he
    rw [wgt_sub p he']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h e he') (by positivity)
  · obtain ⟨e, he, hlt⟩ := hs
    refine ⟨e, Finset.mem_range.2 he, ?_⟩
    rw [wgt_sub p he]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by positivity)

end Dominance

/-! ## Max-profile DP and simultaneous domination -/

/-- Max over strategies of the number of paths with at most `e` upsets. -/
def cmaxDP : ℕ → Net K → ℕ → ℕ
  | 0, d, e => univ.sup (fun τ : Equiv.Perm (Fin K) => if disagree τ d ≤ e then 1 else 0)
  | r + 1, d, e => (pairs K).sup (fun x => shiftC (cnc d x.1 x.2) (cmaxDP r (addNet d x.1 x.2)) e
      + shiftC (cnc d x.2 x.1) (cmaxDP r (addNet d x.2 x.1)) e)

/-- Profile of the best continuation that starts with game `x` (`r` games after it). -/
def cterm (r : ℕ) (d : Net K) (x : Fin K × Fin K) (e : ℕ) : ℕ :=
  shiftC (cnc d x.1 x.2) (cmaxDP r (addNet d x.1 x.2)) e + shiftC (cnc d x.2 x.1) (cmaxDP r (addNet d x.2 x.1)) e

lemma cterm_swap (r : ℕ) (d : Net K) (i j : Fin K) (e : ℕ) : cterm r d (j, i) e = cterm r d (i, j) e := by
  simp only [cterm]; ring

theorem cumv_le_cmaxDP {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (e : ℕ) :
    cumv t d e ≤ cmaxDP n d e := by
  induction t generalizing d e with
  | leaf g =>
    rw [cumv_leaf]
    exact Finset.le_sup (f := fun τ : Equiv.Perm (Fin K) => if disagree τ d ≤ e then 1 else 0) (mem_univ g)
  | @game n i j hij s t ihs iht =>
    rw [cumv_game]
    refine le_trans (add_le_add (shiftC_mono (fun e' => ihs _ e') e) (shiftC_mono (fun e' => iht _ e') e)) ?_
    exact Finset.le_sup (f := fun x : Fin K × Fin K => shiftC (cnc d x.1 x.2) (cmaxDP n (addNet d x.1 x.2)) e
      + shiftC (cnc d x.2 x.1) (cmaxDP n (addNet d x.2 x.1)) e) (show (i, j) ∈ pairs K from mem_pairs.2 hij)

lemma cumv_game_le_cterm {n : ℕ} (i j : Fin K) (hij : i ≠ j) (s t : Strategy K (Equiv.Perm (Fin K)) n)
    (d : Net K) (e : ℕ) : cumv (Strategy.game i j hij s t) d e ≤ cterm n d (i, j) e := by
  rw [cumv_game]
  exact add_le_add (shiftC_mono (fun e' => cumv_le_cmaxDP s _ e') e)
    (shiftC_mono (fun e' => cumv_le_cmaxDP t _ e') e)

/-- Simultaneous domination: some strategy attains `cmaxDP r d e` for every `e < E`. -/
def sdDP (E : ℕ) : ℕ → Net K → Prop
  | 0, _ => True
  | r + 1, d => ∃ x ∈ pairs K, sdDP E r (addNet d x.1 x.2) ∧ sdDP E r (addNet d x.2 x.1) ∧
      ∀ e < E, cterm r d x e = cmaxDP (r + 1) d e

theorem exists_cumv_eq_of_sdDP (hK : 2 ≤ K) (E : ℕ) :
    ∀ (r : ℕ) (d : Net K), sdDP E r d →
      ∃ t : Strategy K (Equiv.Perm (Fin K)) r, ∀ e < E, cumv t d e = cmaxDP r d e := by
  intro r
  induction r with
  | zero =>
    intro d _
    obtain ⟨τ, -, hτ⟩ := Finset.exists_min_image univ (fun σ : Equiv.Perm (Fin K) => disagree σ d)
      univ_nonempty
    refine ⟨.leaf τ, fun e _ => ?_⟩
    rw [cumv_leaf]
    apply le_antisymm
    · exact Finset.le_sup (f := fun σ : Equiv.Perm (Fin K) => if disagree σ d ≤ e then 1 else 0) (mem_univ τ)
    · refine Finset.sup_le (fun σ _ => ?_)
      have := hτ σ (mem_univ σ)
      split_ifs <;> omega
  | succ r ih =>
    intro d hsd
    obtain ⟨x, hx, h1, h2, heq⟩ := hsd
    obtain ⟨ta, hta⟩ := ih _ h1
    obtain ⟨tb, htb⟩ := ih _ h2
    refine ⟨.game x.1 x.2 (mem_pairs.1 hx) ta tb, fun e he => ?_⟩
    rw [cumv_game, ← heq e he, cterm, shiftC_congr hta he, shiftC_congr htb he]

/-- A continuation at `d` that starts with game `x` is beaten, for every `p ∈ (1/2, 1)`, by a
continuation that starts with `y`, if `y`'s children are simultaneously dominated and `y`'s
profile dominates `x`'s (strictly somewhere) below `M = posPart d + r + 1`. -/
theorem not_optimal_of_cterm {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hK : 2 ≤ K) (d : Net K) (hd : Antisymm d) (r E : ℕ) (hE : posPart d + (r + 1) ≤ E)
    (x y : Fin K × Fin K) (hy : y.1 ≠ y.2)
    (hsd1 : sdDP E r (addNet d y.1 y.2)) (hsd2 : sdDP E r (addNet d y.2 y.1))
    (hle : ∀ e < posPart d + (r + 1), cterm r d x e ≤ cterm r d y e)
    (hlt : ∃ e < posPart d + (r + 1), cterm r d x e < cterm r d y e)
    {p : F} (hp : 1 / 2 < p) (hp1 : p < 1) (hx : x.1 ≠ x.2) (s t : Strategy K (Equiv.Perm (Fin K)) r) :
    ∃ t' : Strategy K (Equiv.Perm (Fin K)) (r + 1),
      netStratVal RankCorrect p (Strategy.game x.1 x.2 hx s t) d < netStratVal RankCorrect p t' d := by
  obtain ⟨ta, hta⟩ := exists_cumv_eq_of_sdDP hK E r _ hsd1
  obtain ⟨tb, htb⟩ := exists_cumv_eq_of_sdDP hK E r _ hsd2
  refine ⟨.game y.1 y.2 hy ta tb, ?_⟩
  have hval : ∀ e < posPart d + (r + 1), cumv (Strategy.game y.1 y.2 hy ta tb) d e = cterm r d y e := by
    intro e he
    rw [cumv_game, cterm, shiftC_congr hta (by omega), shiftC_congr htb (by omega)]
  refine netStratVal_lt_of_cumv hp hp1 _ _ d hd (fun e he => ?_) ?_
  · rw [hval e he]
    exact le_trans (cumv_game_le_cterm x.1 x.2 hx s t d e) (hle e he)
  · obtain ⟨e, he, h⟩ := hlt
    refine ⟨e, he, ?_⟩
    rw [hval e he]
    exact lt_of_le_of_lt (cumv_game_le_cterm x.1 x.2 hx s t d e) h

/-! ## Relabelling invariance -/

lemma sup_reindex {ι β : Type*} [SemilatticeSup β] [OrderBot β] {s : Finset ι} (f : ι → β)
    (e : ι ≃ ι) (he : ∀ x, x ∈ s ↔ e x ∈ s) :
    s.sup (fun x => f (e x)) = s.sup f := by
  apply le_antisymm
  · exact Finset.sup_le (fun x hx => Finset.le_sup (f := f) ((he x).1 hx))
  · refine Finset.sup_le (fun x hx => ?_)
    have hx' : e.symm x ∈ s := (he _).2 (by simpa using hx)
    have := Finset.le_sup (f := fun x => f (e x)) hx'
    simpa using this

lemma cnc_relabel (π : Equiv.Perm (Fin K)) (d : Net K) (i j : Fin K) :
    cnc (relabel π d) i j = cnc d (π i) (π j) := rfl

theorem cmaxDP_relabel (π : Equiv.Perm (Fin K)) (r : ℕ) :
    ∀ (d : Net K) (e : ℕ), cmaxDP r (relabel π d) e = cmaxDP r d e := by
  induction r with
  | zero =>
    intro d e
    simp only [cmaxDP, disagree_relabel]
    exact sup_reindex (fun τ : Equiv.Perm (Fin K) => if disagree τ d ≤ e then 1 else 0)
      (Equiv.mulRight π.symm) (by simp)
  | succ r ih =>
    intro d e
    have ih' : ∀ d', cmaxDP r (relabel π d') = cmaxDP r d' := fun d' => funext (ih d')
    simp only [cmaxDP, addNet_relabel, ih', cnc_relabel]
    let f : Fin K × Fin K → ℕ := fun x => shiftC (cnc d x.1 x.2) (cmaxDP r (addNet d x.1 x.2)) e
      + shiftC (cnc d x.2 x.1) (cmaxDP r (addNet d x.2 x.1)) e
    exact sup_reindex f (Equiv.prodCongr π π) (fun x => by simp [mem_pairs, π.injective.eq_iff])

lemma cterm_relabel (π : Equiv.Perm (Fin K)) (r : ℕ) (d : Net K) (x : Fin K × Fin K) (e : ℕ) :
    cterm r (relabel π d) x e = cterm r d (π x.1, π x.2) e := by
  have ih' : ∀ d', cmaxDP r (relabel π d') = cmaxDP r d' := fun d' => funext (cmaxDP_relabel π r d')
  simp only [cterm, addNet_relabel, ih', cnc_relabel]

theorem sdDP_relabel (E : ℕ) (π : Equiv.Perm (Fin K)) (r : ℕ) :
    ∀ d : Net K, sdDP E r (relabel π d) ↔ sdDP E r d := by
  induction r with
  | zero => intro d; exact Iff.rfl
  | succ r ih =>
    intro d
    simp only [sdDP, addNet_relabel, ih, cterm_relabel, cmaxDP_relabel]
    constructor
    · rintro ⟨x, hx, h1, h2, h3⟩
      exact ⟨(π x.1, π x.2), by simpa [mem_pairs, π.injective.eq_iff] using hx, h1, h2, h3⟩
    · rintro ⟨x, hx, h1, h2, h3⟩
      refine ⟨(π.symm x.1, π.symm x.2), by simpa [mem_pairs] using hx, ?_⟩
      simpa using ⟨h1, h2, h3⟩

end NoisyTournament.P1
