import MM33LB.LastGame

/-!
# Knockout inequality `P_W(2m, n + m) ≥ p · P_W(m, n)`

Strategy: first round = `m` disjoint games (pair `k` is player `k` against player `m + k`), then
run any `(m, n)` winner strategy on the `m` first-round winners. Its success is exactly
`p · successW p s'` (`knockout`). Proof: symmetry of the uniform prior under relabelling the pairs
(winners to winners, losers to losers) makes the relative order of the winners uniform; the best
player wins its game with probability `p`.
-/

namespace NoisyTournament
namespace LB

open Finset

section General

variable {F : Type*} [Field F]

/-- Relabel a strategy on `Fin m` to the players `φ i` of `Fin K`. -/
def relabel {m K : ℕ} (φ : Fin m ↪ Fin K) : {n : ℕ} → Strategy m (Fin m) n → Strategy K (Fin K) n
  | _, .leaf x => .leaf (φ x)
  | _, .game i j h a b =>
      .game (φ i) (φ j) (fun e => h (φ.injective e)) (relabel φ a) (relabel φ b)

/-- Winner success for a rank function `r` (smaller = better). -/
def succRk {m : ℕ} (p : F) : {n : ℕ} → Strategy m (Fin m) n → (Fin m → ℕ) → F
  | _, .leaf x, r => if ∀ y, r x ≤ r y then 1 else 0
  | _, .game i j _ a b, r =>
      (if r i < r j then p else 1 - p) * succRk p a r + (if r j < r i then p else 1 - p) * succRk p b r

theorem succRk_congr {m : ℕ} (p : F) {r r' : Fin m → ℕ} (h : ∀ i j, r i < r j ↔ r' i < r' j) :
    ∀ {n : ℕ} (s : Strategy m (Fin m) n), succRk p s r = succRk p s r'
  | _, .leaf x => by
      have : (∀ y, r x ≤ r y) ↔ (∀ y, r' x ≤ r' y) := by
        simp only [← not_lt, h]
      simp only [succRk, this]
  | _, .game i j _ a b => by
      simp only [succRk, h i j, h j i, succRk_congr p h a, succRk_congr p h b]

theorem succRk_perm {m : ℕ} (p : F) (τ : Equiv.Perm (Fin m)) :
    ∀ {n : ℕ} (s : Strategy m (Fin m) n), succRk p s (fun k => (τ k : ℕ)) = succ p payW s τ
  | _, .leaf x => by
      have : (∀ y, (τ x : ℕ) ≤ τ y) ↔ WinnerCorrect x τ := by
        unfold WinnerCorrect
        constructor
        · intro h
          have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) x.2
          have := h (τ.symm ⟨0, hm⟩)
          simp only [Equiv.apply_symm_apply] at this
          omega
        · intro h y; rw [h]; exact Nat.zero_le _
      simp only [succRk, succ, ind, this]
  | _, .game i j _ a b => by
      simp only [succRk, succ, succRk_perm p τ a, succRk_perm p τ b, winProb, Better,
        Fin.lt_def]

/-- `x` is the best of all players and one of the relabelled players. -/
def topIn {m K : ℕ} (σ : Equiv.Perm (Fin K)) (φ : Fin m ↪ Fin K) : Prop :=
  ∃ k, ((σ (φ k) : Fin K) : ℕ) = 0

theorem succ_relabel {m K : ℕ} (p : F) (φ : Fin m ↪ Fin K) (σ : Equiv.Perm (Fin K))
    [Decidable (topIn σ φ)] :
    ∀ {n : ℕ} (s : Strategy m (Fin m) n),
      succ p payW (relabel φ s) σ =
        (if topIn σ φ then 1 else 0) * succRk p s (fun k => ((σ (φ k) : Fin K) : ℕ))
  | _, .leaf x => by
      simp only [relabel, succ, ind, succRk]
      by_cases h0 : WinnerCorrect (φ x) σ
      · have h0' : ((σ (φ x) : Fin K) : ℕ) = 0 := h0
        have ht : topIn σ φ := ⟨x, h0'⟩
        have hmin : ∀ y, ((σ (φ x) : Fin K) : ℕ) ≤ σ (φ y) := fun y => by
          rw [h0']; exact Nat.zero_le _
        rw [if_pos h0, if_pos ht, if_pos hmin, one_mul]
      · have h0' : ¬ ((σ (φ x) : Fin K) : ℕ) = 0 := h0
        rw [if_neg h0]
        by_cases ht : topIn σ φ
        · obtain ⟨k, hk⟩ := ht
          have hmin : ¬ ∀ y, ((σ (φ x) : Fin K) : ℕ) ≤ σ (φ y) := fun h => h0' (by
            have := h k; omega)
          rw [if_neg hmin, mul_zero]
        · rw [if_neg ht, zero_mul]
  | _, .game i j h a b => by
      simp only [relabel, succ, succRk, succ_relabel p φ σ a, succ_relabel p φ σ b, winProb, Better,
        Fin.lt_def]
      ring

/-! ### Rank permutation of an injective rank function -/

/-- Rank of `x` under `r`. -/
def rk {m : ℕ} (r : Fin m → ℕ) (x : Fin m) : ℕ := (univ.filter fun y => r y < r x).card

theorem rk_lt_iff {m : ℕ} {r : Fin m → ℕ} (hr : Function.Injective r) (x y : Fin m) :
    r x < r y ↔ rk r x < rk r y := by
  have mono : ∀ x y, r x < r y → rk r x < rk r y := by
    intro x y hxy
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.trans hxy
    · have : x ∈ univ.filter fun z => r z < r x := hsub (by simp [hxy])
      simp at this
  constructor
  · exact mono x y
  · intro h
    rcases lt_trichotomy (r x) (r y) with h1 | h1 | h1
    · exact h1
    · rw [hr h1] at h; exact absurd h (lt_irrefl _)
    · exact absurd (mono y x h1) (not_lt.2 h.le)

theorem rk_lt {m : ℕ} (r : Fin m → ℕ) (x : Fin m) : rk r x < m := by
  unfold rk
  have : (univ.filter fun y => r y < r x) ⊂ univ := by
    refine ⟨subset_univ _, fun h => ?_⟩
    have := h (mem_univ x); simp at this
  simpa using Finset.card_lt_card this

/-- The rank permutation. -/
noncomputable def rkPerm {m : ℕ} (r : Fin m → ℕ) (hr : Function.Injective r) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun x => (⟨rk r x, rk_lt r x⟩ : Fin m))
    (Finite.injective_iff_bijective.1 fun a b hab => by
      have h : rk r a = rk r b := congrArg Fin.val hab
      rcases lt_trichotomy (r a) (r b) with h1 | h1 | h1
      · exact absurd h (ne_of_lt ((rk_lt_iff hr a b).1 h1))
      · exact hr h1
      · exact absurd h (ne_of_gt ((rk_lt_iff hr b a).1 h1)))

theorem rkPerm_lt_iff {m : ℕ} {r : Fin m → ℕ} (hr : Function.Injective r) (x y : Fin m) :
    r x < r y ↔ ((rkPerm r hr x : Fin m) : ℕ) < (rkPerm r hr y : Fin m) :=
  rk_lt_iff hr x y

/-- Averaging over relabellings: for an injective `r`, `Σ_π succRk (r ∘ π) = Σ_τ succ τ`. -/
theorem sum_succRk_comp {m : ℕ} (p : F) {r : Fin m → ℕ} (hr : Function.Injective r) {n : ℕ}
    (s : Strategy m (Fin m) n) :
    ∑ π : Equiv.Perm (Fin m), succRk p s (fun k => r (π k)) = ∑ τ, succ p payW s τ := by
  have h1 : ∀ π : Equiv.Perm (Fin m),
      succRk p s (fun k => r (π k)) = succ p payW s (rkPerm r hr * π) := by
    intro π
    rw [← succRk_perm]
    apply succRk_congr
    intro i j
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact rkPerm_lt_iff hr (π i) (π j)
  simp only [h1]
  exact Equiv.sum_comp (Equiv.mulLeft (rkPerm r hr)) (fun τ => succ p payW s τ)

/-! ### Sequential first-round games -/

/-- Play the games `pr 0, pr 1, …, pr (r-1)` in order, then continue with `cont c`, where `c k`
records whether the first-listed player of game `k` won. -/
def seqG {K : ℕ} {α : Type} {n : ℕ} :
    (r : ℕ) → (pr : Fin r → Fin K × Fin K) → (∀ k, (pr k).1 ≠ (pr k).2) →
      ((Fin r → Bool) → Strategy K α n) → Strategy K α (n + r)
  | 0, _, _, cont => cont Fin.elim0
  | r + 1, pr, h, cont =>
      .game (pr 0).1 (pr 0).2 (h 0)
        (seqG r (fun k => pr k.succ) (fun k => h k.succ) (fun c => cont (Fin.cons true c)))
        (seqG r (fun k => pr k.succ) (fun k => h k.succ) (fun c => cont (Fin.cons false c)))

/-- Probability of result `x` in game `e`. -/
def pairProb {K : ℕ} (p : F) (σ : Equiv.Perm (Fin K)) (e : Fin K × Fin K) (x : Bool) : F :=
  if x then winProb p σ e.1 e.2 else winProb p σ e.2 e.1

theorem succ_seqG {K : ℕ} {α : Type} {n : ℕ} (p : F) (pay : α → Equiv.Perm (Fin K) → F)
    (σ : Equiv.Perm (Fin K)) :
    ∀ (r : ℕ) (pr : Fin r → Fin K × Fin K) (h : ∀ k, (pr k).1 ≠ (pr k).2)
      (cont : (Fin r → Bool) → Strategy K α n),
      succ p pay (seqG r pr h cont) σ =
        ∑ c : Fin r → Bool, (∏ k, pairProb p σ (pr k) (c k)) * succ p pay (cont c) σ
  | 0, pr, h, cont => by
      simp only [seqG, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul]
      congr 2 <;> exact Subsingleton.elim _ _
  | r + 1, pr, h, cont => by
      rw [seqG, succ, succ_seqG p pay σ r, succ_seqG p pay σ r]
      rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        pairProb, if_true, Bool.false_eq_true, if_false, Finset.mul_sum]
      congr 1 <;> refine sum_congr rfl fun c _ => ?_ <;> ring

end General

/-! ### The knockout strategy -/

section Knockout

variable {F : Type*} [Field F] (p : F)

/-- First-round winner of pair `k` (`c k = true`: player `k` won, else player `m + k`). -/
def wP {m : ℕ} (c : Fin m → Bool) (k : Fin m) : Fin (m + m) :=
  if c k then Fin.castAdd m k else Fin.natAdd m k

/-- First-round loser of pair `k`. -/
def lP {m : ℕ} (c : Fin m → Bool) (k : Fin m) : Fin (m + m) :=
  if c k then Fin.natAdd m k else Fin.castAdd m k

theorem val_wP {m : ℕ} (c : Fin m → Bool) (k : Fin m) :
    ((wP c k : Fin (m + m)) : ℕ) = if c k then (k : ℕ) else m + k := by
  unfold wP; split_ifs <;> simp <;> omega

theorem val_lP {m : ℕ} (c : Fin m → Bool) (k : Fin m) :
    ((lP c k : Fin (m + m)) : ℕ) = if c k then m + k else (k : ℕ) := by
  unfold lP; split_ifs <;> simp <;> omega

theorem wP_injective {m : ℕ} (c : Fin m → Bool) : Function.Injective (wP c) := by
  intro a b h
  have := congrArg Fin.val h
  rw [val_wP, val_wP] at this
  apply Fin.ext
  have ha := a.2; have hb := b.2
  split_ifs at this <;> omega

/-- The winners as an embedding. -/
def wEmb {m : ℕ} (c : Fin m → Bool) : Fin m ↪ Fin (m + m) := ⟨wP c, wP_injective c⟩

theorem sumElim_bijective {m : ℕ} (c : Fin m → Bool) :
    Function.Bijective (Sum.elim (wP c) (lP c)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;>
    have h' := congrArg Fin.val h <;>
    simp only [val_wP, val_lP] at h' <;>
    have ha := a.2 <;> have hb := b.2
  all_goals first
    | (apply Fin.ext; split_ifs at h' <;> omega)
    | (exfalso; split_ifs at h' with h1 h2 <;> (try omega) <;>
        (have : a = b := Fin.ext (by omega)) <;> subst this <;> simp_all)

/-- Winners and losers parametrise all players. -/
noncomputable def psi {m : ℕ} (c : Fin m → Bool) : Fin m ⊕ Fin m ≃ Fin (m + m) :=
  Equiv.ofBijective _ (sumElim_bijective c)

/-- Relabelling of the pairs by `π`, winners to winners and losers to losers. -/
noncomputable def pairPerm {m : ℕ} (c : Fin m → Bool) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + m)) :=
  (psi c).symm.trans ((Equiv.sumCongr π π).trans (psi c))

theorem pairPerm_w {m : ℕ} (c : Fin m → Bool) (π : Equiv.Perm (Fin m)) (k : Fin m) :
    pairPerm c π (wP c k) = wP c (π k) := by
  have : (psi c).symm (wP c k) = Sum.inl k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [pairPerm, Equiv.trans_apply, this, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem pairPerm_l {m : ℕ} (c : Fin m → Bool) (π : Equiv.Perm (Fin m)) (k : Fin m) :
    pairPerm c π (lP c k) = lP c (π k) := by
  have : (psi c).symm (lP c k) = Sum.inr k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [pairPerm, Equiv.trans_apply, this, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

/-- Probability of the first-round results `c` given `σ`. -/
def Pc {m : ℕ} (c : Fin m → Bool) (σ : Equiv.Perm (Fin (m + m))) : F :=
  ∏ k, winProb p σ (wP c k) (lP c k)

theorem Pc_mul_pairPerm {m : ℕ} (c : Fin m → Bool) (π : Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin (m + m))) : Pc p c (σ * pairPerm c π) = Pc p c σ := by
  unfold Pc
  have : ∀ k, winProb p (σ * pairPerm c π) (wP c k) (lP c k) =
      winProb p σ (wP c (π k)) (lP c (π k)) := by
    intro k
    show winProb p σ (pairPerm c π (wP c k)) (pairPerm c π (lP c k)) = _
    rw [pairPerm_w, pairPerm_l]
  simp only [this]
  exact Equiv.prod_comp π (fun k => winProb p σ (wP c k) (lP c k))

theorem topIn_mul_pairPerm {m : ℕ} (c : Fin m → Bool) (π : Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin (m + m))) : topIn (σ * pairPerm c π) (wEmb c) ↔ topIn σ (wEmb c) := by
  unfold topIn
  simp only [wEmb, Function.Embedding.coeFn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
    pairPerm_w]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨π k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨π.symm k, by simpa using hk⟩

theorem pairProb_eq {m : ℕ} (c : Fin m → Bool) (σ : Equiv.Perm (Fin (m + m))) (k : Fin m) :
    pairProb p σ (Fin.castAdd m k, Fin.natAdd m k) (c k) = winProb p σ (wP c k) (lP c k) := by
  unfold pairProb wP lP
  cases c k <;> simp

/-- Winner of pair `k` when the result is `x`. -/
def wB {m : ℕ} (x : Bool) (k : Fin m) : Fin (m + m) :=
  if x then Fin.castAdd m k else Fin.natAdd m k

/-- Loser of pair `k` when the result is `x`. -/
def lB {m : ℕ} (x : Bool) (k : Fin m) : Fin (m + m) :=
  if x then Fin.natAdd m k else Fin.castAdd m k

/-- Factor of pair `k` in the product form of `Pc · [best player is a winner]`. -/
def Gk {m : ℕ} (σ : Equiv.Perm (Fin (m + m))) (kstar : Fin m) (vstar : Bool) (k : Fin m)
    (x : Bool) : F :=
  winProb p σ (wB x k) (lB x k) * (if k = kstar then (if x = vstar then 1 else 0) else 1)

/-- Summing over the first-round results: the best player is a winner with probability `p`. -/
theorem sum_Pc_topIn {m : ℕ} (σ : Equiv.Perm (Fin (m + m))) (hm : 0 < m)
    [∀ c : Fin m → Bool, Decidable (topIn σ (wEmb c))] :
    ∑ c : Fin m → Bool, Pc p c σ * (if topIn σ (wEmb c) then 1 else 0) = p := by
  -- the best player and its pair
  set t := σ.symm ⟨0, by omega⟩ with ht
  have hσt : ((σ t : Fin (m + m)) : ℕ) = 0 := by simp [ht]
  obtain ⟨kstar, vstar, hpair⟩ : ∃ kstar : Fin m, ∃ vstar : Bool,
      t = (if vstar then Fin.castAdd m kstar else Fin.natAdd m kstar) := by
    by_cases h : (t : ℕ) < m
    · exact ⟨⟨t, h⟩, true, Fin.ext (by simp)⟩
    · exact ⟨⟨t - m, by have := t.2; omega⟩, false, Fin.ext (by simp; omega)⟩
  have key : ∀ c : Fin m → Bool, topIn σ (wEmb c) ↔ c kstar = vstar := by
    intro c
    unfold topIn
    simp only [wEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : wP c k = t := by
        apply σ.injective; apply Fin.ext; rw [hk, hσt]
      have h2 := congrArg Fin.val h1
      rw [val_wP, hpair] at h2
      have hk2 := k.2; have hks := kstar.2
      cases hc : c k <;> cases hv : vstar <;> simp only [hc, hv, if_true, Bool.false_eq_true,
        if_false, Fin.coe_castAdd, Fin.coe_natAdd] at h2 <;>
        (try omega) <;> (have : k = kstar := Fin.ext (by omega)) <;> subst this <;>
        simp_all
    · intro h
      refine ⟨kstar, ?_⟩
      have : wP c kstar = t := by
        rw [hpair]; unfold wP; rw [h]
      rw [this, hσt]
  have hrew : ∀ c : Fin m → Bool, Pc p c σ * (if topIn σ (wEmb c) then 1 else 0) =
      ∏ k, Gk p σ kstar vstar k (c k) := by
    intro c
    unfold Gk
    rw [Finset.prod_mul_distrib, Pc]
    congr 1
    rw [Finset.prod_ite_eq' univ kstar, if_pos (mem_univ _)]
    simp only [key c]
  rw [Finset.sum_congr rfl (fun c _ => hrew c), ← Fintype.prod_sum]
  rw [Finset.prod_eq_single kstar]
  · unfold Gk
    simp only [if_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ]
    have htw : wB vstar kstar = t := by rw [hpair]; rfl
    rw [htw]
    apply winProb_of_lt
    have hne : lB vstar kstar ≠ t := by
      rw [hpair]; unfold lB
      intro e; have := congrArg Fin.val e; have := kstar.2
      cases vstar <;> simp at * <;> omega
    rw [Fin.lt_def, hσt]
    exact Nat.pos_of_ne_zero (fun h => hne (σ.injective (Fin.ext (by rw [h, hσt]))))
  · intro k _ hk
    unfold Gk
    simp only [hk, if_false, mul_one, Fintype.sum_bool, wB, lB, if_true, Bool.false_eq_true]
    have hne : Fin.castAdd m k ≠ Fin.natAdd m k := by
      intro e; have := congrArg Fin.val e; simp at this; have := k.2; omega
    exact winProb_add p hne σ
  · intro h; exact absurd (mem_univ _) h

theorem pair_ne {m : ℕ} (k : Fin m) : Fin.castAdd m k ≠ Fin.natAdd m k := by
  intro e; have := congrArg Fin.val e; simp at this; have := k.2; omega

/-- The knockout strategy: first round `k` vs `m + k` for every `k`, then `s'` on the winners. -/
def koStrat {m n : ℕ} (s' : Strategy m (Fin m) n) : Strategy (m + m) (Fin (m + m)) (n + m) :=
  seqG m (fun k => (Fin.castAdd m k, Fin.natAdd m k)) (fun k => pair_ne k)
    (fun c => relabel (wEmb c) s')

theorem pos_of_strategy {m n : ℕ} (s : Strategy m (Fin m) n) : 0 < m := by
  cases s with
  | leaf x => exact lt_of_le_of_lt (Nat.zero_le _) x.2
  | game i _ _ _ _ => exact lt_of_le_of_lt (Nat.zero_le _) i.2

theorem knockout_sum {m n : ℕ} (s' : Strategy m (Fin m) n) :
    (m.factorial : F) * ∑ σ, succ p payW (koStrat s') σ =
      p * ((m + m).factorial : F) * ∑ τ, succ p payW s' τ := by
  classical
  have hm := pos_of_strategy s'
  set S' := ∑ τ, succ p payW s' τ with hS'
  -- expand the first round
  have e1 : ∀ σ, succ p payW (koStrat s') σ = ∑ c : Fin m → Bool,
      Pc p c σ * ((if topIn σ (wEmb c) then 1 else 0) *
        succRk p s' (fun k => ((σ (wEmb c k) : Fin (m + m)) : ℕ))) := by
    intro σ
    rw [koStrat, succ_seqG]
    refine sum_congr rfl fun c _ => ?_
    rw [succ_relabel]
    congr 1
    exact Finset.prod_congr rfl fun k _ => pairProb_eq p c σ k
  simp only [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  -- for each c, average over relabellings of the pairs
  have e2 : ∀ c : Fin m → Bool, (m.factorial : F) * ∑ σ : Equiv.Perm (Fin (m + m)),
      Pc p c σ * ((if topIn σ (wEmb c) then 1 else 0) *
        succRk p s' (fun k => ((σ (wEmb c k) : Fin (m + m)) : ℕ))) =
      ∑ σ : Equiv.Perm (Fin (m + m)), Pc p c σ * (if topIn σ (wEmb c) then 1 else 0) * S' := by
    intro c
    have hπ : ∀ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin (m + m)),
        Pc p c σ * ((if topIn σ (wEmb c) then 1 else 0) *
          succRk p s' (fun k => ((σ (wEmb c k) : Fin (m + m)) : ℕ))) =
        ∑ σ : Equiv.Perm (Fin (m + m)), Pc p c σ * ((if topIn σ (wEmb c) then 1 else 0) *
          succRk p s' (fun k => ((σ (wEmb c (π k)) : Fin (m + m)) : ℕ))) := by
      intro π
      rw [← Equiv.sum_comp (Equiv.mulRight (pairPerm c π))]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Equiv.coe_mulRight]
      rw [Pc_mul_pairPerm]
      have ht := topIn_mul_pairPerm c π σ
      congr 2
      · exact if_congr ht rfl rfl
      · congr 1
        funext k
        simp only [wEmb, Function.Embedding.coeFn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
          pairPerm_w]
    have hcard : (m.factorial : F) = ∑ _π : Equiv.Perm (Fin m), (1 : F) := by
      simp [Finset.card_univ, Fintype.card_perm]
    rw [hcard, Finset.sum_mul, one_mul]
    rw [Finset.sum_congr rfl fun π _ => hπ π, Finset.sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp only [← Finset.mul_sum]
    have hinj : Function.Injective (fun k => ((σ (wEmb c k) : Fin (m + m)) : ℕ)) := by
      intro a b h
      exact (wEmb c).injective (σ.injective (Fin.ext h))
    rw [sum_succRk_comp p hinj s']
    ring
  simp only [e2]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have e3 : ∀ σ : Equiv.Perm (Fin (m + m)),
      ∑ c : Fin m → Bool, Pc p c σ * (if topIn σ (wEmb c) then 1 else 0) = p :=
    fun σ => sum_Pc_topIn p σ hm
  simp only [e3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- **Knockout identity.** The knockout strategy built from any `(m, n)` winner strategy `s'`
has winner success exactly `p · successW p s'` (any field of characteristic 0, any `p`). -/
theorem knockout [CharZero F] {m n : ℕ} (s' : Strategy m (Fin m) n) :
    successW p (koStrat s') = p * successW p s' := by
  have hm := pos_of_strategy s'
  have h := knockout_sum p s'
  unfold successW
  rw [success_eq, success_eq]
  have h1 : (m.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have h2 : ((m + m).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (m + m))
  field_simp
  linear_combination h

end Knockout

/-- **Knockout inequality (paper form).** For every field `F`, every `p`, `m`, and `N ≥ m`:
if `v` is the optimal winner probability for `m` players and horizon `N - m`, and `v'` the
optimal one for `2m` players and horizon `N`, then `p · v ≤ v'`; i.e.
`P_W(2m, N) ≥ p · P_W(m, N - m)`. -/
theorem knockout_isOptimal {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (p : F) {m N : ℕ} (hN : m ≤ N)
    {v v' : F} (hv : IsOptimalW p m (N - m) v) (hv' : IsOptimalW p (2 * m) N v') : p * v ≤ v' := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + m := ⟨N - m, by omega⟩
  rw [Nat.add_sub_cancel] at hv
  rw [two_mul] at hv'
  obtain ⟨s', hs'⟩ := hv.2
  have := hv'.1 (koStrat s')
  have hk := knockout p s'
  unfold successW at hk
  rw [hk, hs'] at this
  exact this

end LB
end NoisyTournament
