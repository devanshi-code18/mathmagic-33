import NoisyTournaments.P1.Uniform

/-!
# P1(d): locality lemma (kernel-checked, general `K`, general `p ∈ [1/2, 1)`)

T5: "the value and the optimal games at `(d, r)` depend only on the window
`W_{r-1}(d) = {(σ, D_σ) : D_σ ≤ r - 1}`", where `D_σ = gap d σ = dis σ - min dis` is the upset gap
of order `σ` behind the leaders (maximum-likelihood orders) at net state `d`.

* `upath_eq`: upsets of a path = disagreements of the guess with the start state + games on the
  path won by the worse player in the guess.
* `netStratVal_eq_leader`: `netStratVal p t d = L(d) · p^r · Ψ(p, t, d)` with `L(d)` the leader
  likelihood and `Ψ(p, t, d) = Σ_ω ((1-p)/p)^(D_{g(ω)} + upsets of g(ω) on ω)`.
* `locality_psi`: if `window d r = window d' r` then for every strategy `t` there is a strategy
  `t'` with the same games (only leaf guesses changed) and `Ψ(p,t,d) ≤ Ψ(p,t',d')`.
* `locality`: hence (for `p ∈ [1/2, 1)`) optimal continuations at `d` and at `d'` correspond with
  the same games, their leader-normalised values are equal, and the sets of optimal first games
  coincide.
-/

namespace NoisyTournament.P1

open Finset NoisyTournament NoisyTournament.ImplP1V

variable {K : ℕ}

/-! ## One step and the path identity -/

lemma cnc_add_disagree (σ : Equiv.Perm (Fin K)) {d : Net K} (hd : Antisymm d) {i j : Fin K}
    (hij : i ≠ j) :
    cnc d i j + disagree σ (addNet d i j) = disagree σ d + (if Better σ i j then 0 else 1) := by
  have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
  have hσv : (σ i).val ≠ (σ j).val := fun h => hσ (Fin.ext h)
  have h1 := hd i j
  have key : ∀ a b, (if Better σ a b then 0 else (addNet d i j a b).toNat)
      + ((if a = i then (if b = j then (if Better σ i j then 0 else cnc d i j) else 0) else 0)
      + (if a = j then (if b = i then (if Better σ i j then cnc d i j else 0) else 0) else 0))
      = (if Better σ a b then 0 else (d a b).toNat)
        + (if a = i then (if b = j then (if Better σ i j then 0 else 1) else 0) else 0) := by
    intro a b
    by_cases hA : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hA
      simp only [addNet, cnc, Better, and_self, if_true, Ne.symm hij, if_false]
      have : ¬ (a = b ∧ b = a) := fun h => hij h.1
      simp only [Fin.lt_def] at *
      split_ifs <;> omega
    · by_cases hB : a = j ∧ b = i
      · obtain ⟨rfl, rfl⟩ := hB
        have hn : ¬ (b = a ∧ a = b) := fun h => hij h.1
        simp only [addNet, cnc, Better, hn, and_self, if_true, if_false, hij, Ne.symm hij]
        simp only [Fin.lt_def] at *
        split_ifs <;> omega
      · have e : addNet d i j a b = d a b := by simp only [addNet, hA, hB, if_false]
        rw [e]
        have c1 : (if a = i then (if b = j then (if Better σ i j then 0 else cnc d i j) else 0) else 0) = 0 := by
          split_ifs <;> simp_all
        have c2 : (if a = j then (if b = i then (if Better σ i j then cnc d i j else 0) else 0) else 0) = 0 := by
          split_ifs <;> simp_all
        have c3 : (if a = i then (if b = j then (if Better σ i j then 0 else 1) else 0) else 0) = 0 := by
          split_ifs <;> simp_all
        rw [c1, c2, c3]
  have := congrArg (fun f : Fin K → Fin K → ℕ => ∑ a, ∑ b, f a b) (funext₂ key)
  simp only [Finset.sum_add_distrib] at this
  have s1 : ∀ c : ℕ, (∑ a : Fin K, ∑ b : Fin K, (if a = i then (if b = j then c else 0) else 0)) = c := by
    intro c; simp
  have s2 : ∀ c : ℕ, (∑ a : Fin K, ∑ b : Fin K, (if a = j then (if b = i then c else 0) else 0)) = c := by
    intro c; simp
  rw [s1, s2, s1] at this
  have e1 : (if Better σ i j then 0 else cnc d i j) + (if Better σ i j then cnc d i j else 0) = cnc d i j := by
    split_ifs <;> simp
  unfold disagree
  omega

/-- **Path identity.** -/
theorem upath_eq {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d)
    (ω : Fin n → Bool) :
    upath t d ω = disagree (t.leafGuess ω) d + t.upsets (t.leafGuess ω) ω := by
  induction t generalizing d with
  | leaf g => simp [upath, Strategy.leafGuess, Strategy.upsets]
  | @game n i j hij s t ihs iht =>
    cases h0 : ω 0
    · simp only [upath, Strategy.leafGuess, Strategy.upsets, h0, Bool.false_eq_true, if_false]
      rw [iht _ (antisymm_addNet hd (Ne.symm hij))]
      have := cnc_add_disagree (t.leafGuess (Fin.tail ω)) hd (Ne.symm hij)
      omega
    · simp only [upath, Strategy.leafGuess, Strategy.upsets, h0, if_true]
      rw [ihs _ (antisymm_addNet hd hij)]
      have := cnc_add_disagree (s.leafGuess (Fin.tail ω)) hd hij
      omega

lemma upsets_le {α : Type} (σ : Equiv.Perm (Fin K)) {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool) :
    t.upsets σ ω ≤ n := by
  induction t with
  | leaf g => simp [Strategy.upsets]
  | @game n i j hij s t ihs iht =>
    simp only [Strategy.upsets]
    have h1 := ihs (Fin.tail ω)
    have h2 := iht (Fin.tail ω)
    split_ifs <;> omega

/-! ## Leader normalisation -/

/-- Leader-normalised value: `Σ_ω ((1-p)/p)^(D_{g(ω)} + upsets)`. -/
def psiV {F : Type*} [Field F] (p : F) {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) : F :=
  ∑ ω : Fin n → Bool, ((1 - p) / p) ^ (gap d (t.leafGuess ω) + t.upsets (t.leafGuess ω) ω)

lemma minDis_le (σ : Equiv.Perm (Fin K)) (d : Net K) : minDis d ≤ disagree σ d :=
  Finset.inf'_le _ (mem_univ σ)

lemma exists_leader (d : Net K) : ∃ σ : Equiv.Perm (Fin K), IsLeader d σ := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_min_image univ (fun σ : Equiv.Perm (Fin K) => disagree σ d)
    univ_nonempty
  exact ⟨τ, le_antisymm (Finset.le_inf' _ _ (fun σ _ => hτ σ (mem_univ σ))) (minDis_le τ d)⟩

/-- **Leader factorisation**: `netStratVal p t d = L(d) · p^n · Ψ(p, t, d)`, `L(d)` the
likelihood of any leader `σ*`. -/
theorem netStratVal_eq_leader {F : Type*} [Field F] (p : F) (hp : p ≠ 0) {n : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d) (σs : Equiv.Perm (Fin K))
    (hs : IsLeader d σs) :
    netStratVal RankCorrect p t d = netLik p σs d * p ^ n * psiV p t d := by
  rw [netStratVal_eq_sum_upath p t d hd, psiV, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have hu := upath_le t d hd ω
  have he := upath_eq t d hd ω
  have hm := minDis_le (t.leafGuess ω) d
  have hsum := agree_add_disagree σs d
  rw [netLik_eq_pow]
  unfold IsLeader at hs
  unfold gap
  set u := upath t d ω with hudef
  set g := t.leafGuess ω
  set k := t.upsets g ω
  -- p^(M-u) q^u = p^M (q/p)^u
  have hq : (1 - p) = p * ((1 - p) / p) := by field_simp
  have h1 : p ^ (posPart d + n - u) * (1 - p) ^ u = p ^ (posPart d + n) * ((1 - p) / p) ^ u := by
    conv_lhs => rw [hq, mul_pow]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hu]
  have hmP : minDis d ≤ posPart d := by omega
  rw [h1, show u = minDis d + (disagree g d - minDis d + k) by omega,
    show agree σs d = posPart d - minDis d by omega, hs, pow_add ((1 - p) / p), pow_add p (posPart d),
    div_pow]
  have hP : p ^ posPart d = p ^ (posPart d - minDis d) * p ^ minDis d := by
    rw [← pow_add, Nat.sub_add_cancel hmP]
  rw [hP]
  have : p ^ minDis d ≠ 0 := pow_ne_zero _ hp
  field_simp

/-! ## Replacing leaf guesses -/

/-- `t` with the leaf guess at path `ω` replaced by `f ω` (same games). -/
def reguess {α : Type} : {n : ℕ} → Strategy K α n → ((Fin n → Bool) → α) → Strategy K α n
  | _, .leaf _, f => .leaf (f Fin.elim0)
  | _, .game i j h a b, f =>
      .game i j h (reguess a (fun ω => f (Fin.cons true ω))) (reguess b (fun ω => f (Fin.cons false ω)))

lemma leafGuess_reguess {α : Type} {n : ℕ} (t : Strategy K α n) (f : (Fin n → Bool) → α)
    (ω : Fin n → Bool) : (reguess t f).leafGuess ω = f ω := by
  induction t with
  | leaf g => simp only [reguess, Strategy.leafGuess]; exact congrArg f (Subsingleton.elim _ _)
  | @game n i j hij a b iha ihb =>
    simp only [reguess, Strategy.leafGuess]
    split_ifs with h
    · rw [iha]; congr 1; conv_rhs => rw [← Fin.cons_self_tail ω]
      rw [h]
    · have h' : ω 0 = false := by simpa using h
      rw [ihb]; congr 1; conv_rhs => rw [← Fin.cons_self_tail ω]
      rw [h']

lemma upsets_reguess {α : Type} (σ : Equiv.Perm (Fin K)) {n : ℕ} (t : Strategy K α n)
    (f : (Fin n → Bool) → α) (ω : Fin n → Bool) : (reguess t f).upsets σ ω = t.upsets σ ω := by
  induction t with
  | leaf g => rfl
  | @game n i j hij a b iha ihb => simp only [reguess, Strategy.upsets, iha, ihb]

lemma firstPair_reguess {α : Type} {n : ℕ} (t : Strategy K α (n + 1)) (f : (Fin (n + 1) → Bool) → α) :
    firstPair (reguess t f) = firstPair t := by
  cases t with
  | game i j h a b => rfl

/-! ## Locality -/

/-- The window `W_{r-1}(d)`: the gap `D_σ` of every order within `r - 1` upsets of the leaders
(`none` for the others). -/
def window (d : Net K) (r : ℕ) : Equiv.Perm (Fin K) → Option ℕ :=
  fun σ => if gap d σ < r then some (gap d σ) else none

lemma gap_eq_of_window {d d' : Net K} {r : ℕ} (hw : window d r = window d' r)
    {σ : Equiv.Perm (Fin K)} (h : gap d σ < r) : gap d' σ = gap d σ := by
  have := congrFun hw σ
  unfold window at this
  rw [if_pos h] at this
  by_cases h' : gap d' σ < r
  · rw [if_pos h'] at this; exact (Option.some.inj this).symm
  · rw [if_neg h'] at this; exact absurd this (by simp)

/-- **Locality (strategy form).** If `d`, `d'` have the same window `W_{r-1}`, every strategy `t`
with `r` games left has a strategy `t'` with the same games (only leaf guesses changed) whose
leader-normalised value at `d'` is at least that of `t` at `d`, for every `p ∈ (0, 1]` with
`(1-p)/p ≤ 1`. -/
theorem locality_psi {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {p : F}
    (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {d d' : Net K} {r : ℕ} (hw : window d r = window d' r)
    (t : Strategy K (Equiv.Perm (Fin K)) r) :
    ∃ f : (Fin r → Bool) → Equiv.Perm (Fin K), psiV p t d ≤ psiV p (reguess t f) d' := by
  classical
  have hmin : ∀ ω : Fin r → Bool, ∃ g : Equiv.Perm (Fin K), ∀ σ,
      gap d' g + t.upsets g ω ≤ gap d' σ + t.upsets σ ω := by
    intro ω
    obtain ⟨g, -, hg⟩ := Finset.exists_min_image univ
      (fun σ : Equiv.Perm (Fin K) => gap d' σ + t.upsets σ ω) univ_nonempty
    exact ⟨g, fun σ => hg σ (mem_univ σ)⟩
  choose f hf using hmin
  refine ⟨f, Finset.sum_le_sum (fun ω _ => ?_)⟩
  rw [leafGuess_reguess, upsets_reguess]
  have hp0 : 0 < p := by linarith
  have hb0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  have hb1 : (1 - p) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  apply pow_le_pow_of_le_one hb0 hb1
  set g := t.leafGuess ω
  by_cases hg : gap d g < r
  · have := hf ω g
    rw [gap_eq_of_window hw hg] at this
    exact this
  · obtain ⟨σ0, hσ0⟩ := exists_leader d'
    have h0 : gap d' σ0 = 0 := by unfold gap; rw [hσ0]; simp
    have := hf ω σ0
    have hu := upsets_le σ0 t ω
    omega

/-- **Locality lemma (P1(d)).** Let `d`, `d'` be antisymmetric net states with the same window
`W_{r-1}` (same orders within `r - 1` upsets of the leaders, with the same gaps), and
`p ∈ [1/2, 1)`. Then (i) every optimal continuation `t` at `d` (r games left) becomes an optimal
continuation at `d'` after changing only its leaf guesses; (ii) optimal continuations at `d` and
`d'` have equal leader-normalised values `netStratVal / (L · p^r)`; (iii) the sets of optimal
first games at `d` and at `d'` coincide. -/
theorem locality {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {p : F}
    (hp : 1 / 2 ≤ p) (hp1 : p < 1) {d d' : Net K} (hd : Antisymm d) (hd' : Antisymm d') {r : ℕ}
    (hw : window d r = window d' r) (σs σs' : Equiv.Perm (Fin K)) (hs : IsLeader d σs)
    (hs' : IsLeader d' σs') :
    (∀ t : Strategy K (Equiv.Perm (Fin K)) r, ContOptimal p d t →
      ∃ f, ContOptimal p d' (reguess t f)) ∧
    (∀ (t t' : Strategy K (Equiv.Perm (Fin K)) r), ContOptimal p d t → ContOptimal p d' t' →
      netStratVal RankCorrect p t d / (netLik p σs d * p ^ r)
        = netStratVal RankCorrect p t' d' / (netLik p σs' d' * p ^ r)) ∧
    (∀ x : Fin K × Fin K, ∀ {n : ℕ} (hn : r = n + 1),
      (∃ t : Strategy K (Equiv.Perm (Fin K)) (n + 1), ContOptimal p d (hn ▸ t) ∧ firstPair t = x) ↔
      (∃ t : Strategy K (Equiv.Perm (Fin K)) (n + 1), ContOptimal p d' (hn ▸ t) ∧ firstPair t = x)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hw' : window d' r = window d r := hw.symm
  have hL : ∀ (e : Net K) (σ : Equiv.Perm (Fin K)), 0 < netLik p σ e * p ^ r := by
    intro e σ; rw [netLik_eq_pow]; positivity
  -- ContOptimal ↔ psi-maximal
  have hiff : ∀ (e : Net K) (he : Antisymm e) (σ : Equiv.Perm (Fin K)) (hσ : IsLeader e σ)
      (t : Strategy K (Equiv.Perm (Fin K)) r),
      ContOptimal p e t ↔ ∀ t' : Strategy K (Equiv.Perm (Fin K)) r, psiV p t' e ≤ psiV p t e := by
    intro e he σ hσ t
    unfold ContOptimal
    simp only [netStratVal_eq_leader p hp0.ne' _ e he σ hσ]
    exact forall_congr' (fun t' => mul_le_mul_iff_of_pos_left (hL e σ))
  have hval : ∀ (e : Net K) (he : Antisymm e) (σ : Equiv.Perm (Fin K)) (hσ : IsLeader e σ)
      (t : Strategy K (Equiv.Perm (Fin K)) r),
      netStratVal RankCorrect p t e / (netLik p σ e * p ^ r) = psiV p t e := by
    intro e he σ hσ t
    rw [netStratVal_eq_leader p hp0.ne' _ e he σ hσ]
    have hN : netLik p σ e ≠ 0 := by rw [netLik_eq_pow]; positivity
    have hP : p ^ r ≠ 0 := pow_ne_zero _ hp0.ne'
    field_simp
  -- transfer of optimality
  have transfer : ∀ (e e' : Net K) (he : Antisymm e) (he' : Antisymm e') (σ σ' : Equiv.Perm (Fin K))
      (hσ : IsLeader e σ) (hσ' : IsLeader e' σ') (hee : window e r = window e' r)
      (hee' : window e' r = window e r) (t : Strategy K (Equiv.Perm (Fin K)) r), ContOptimal p e t →
      ∃ f, ContOptimal p e' (reguess t f) ∧ psiV p t e ≤ psiV p (reguess t f) e' := by
    intro e e' he he' σ σ' hσ hσ' hee hee' t ht
    obtain ⟨f, hf⟩ := locality_psi hp hp1.le hee t
    refine ⟨f, (hiff e' he' σ' hσ' _).2 (fun s' => ?_), hf⟩
    obtain ⟨g, hg⟩ := locality_psi hp hp1.le hee' s'
    exact le_trans hg (le_trans ((hiff e he σ hσ t).1 ht _) hf)
  refine ⟨fun t ht => ?_, fun t t' ht ht' => ?_, fun x n hn => ?_⟩
  · obtain ⟨f, hf, -⟩ := transfer d d' hd hd' σs σs' hs hs' hw hw' t ht
    exact ⟨f, hf⟩
  · rw [hval d hd σs hs, hval d' hd' σs' hs']
    obtain ⟨f, -, hf⟩ := transfer d d' hd hd' σs σs' hs hs' hw hw' t ht
    obtain ⟨g, -, hg⟩ := transfer d' d hd' hd σs' σs hs' hs hw' hw t' ht'
    exact le_antisymm (le_trans hf ((hiff d' hd' σs' hs' t').1 ht' _))
      (le_trans hg ((hiff d hd σs hs t).1 ht _))
  · subst hn
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨f, hf, -⟩ := transfer d d' hd hd' σs σs' hs hs' hw hw' t ht
      exact ⟨reguess t f, hf, by rw [firstPair_reguess, hx]⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨f, hf, -⟩ := transfer d' d hd' hd σs' σs hs' hs hw' hw t ht
      exact ⟨reguess t f, hf, by rw [firstPair_reguess, hx]⟩

/-- **Locality, optimal first games (P1(d)).** With `n + 1` games left, states with the same
window `W_n` have the same set of optimal first games, for every `p ∈ [1/2, 1)`. -/
theorem locality_firstGames {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {p : F}
    (hp : 1 / 2 ≤ p) (hp1 : p < 1) {d d' : Net K} (hd : Antisymm d) (hd' : Antisymm d') {n : ℕ}
    (hw : window d (n + 1) = window d' (n + 1)) (x : Fin K × Fin K) :
    (∃ t : Strategy K (Equiv.Perm (Fin K)) (n + 1), ContOptimal p d t ∧ firstPair t = x) ↔
    (∃ t : Strategy K (Equiv.Perm (Fin K)) (n + 1), ContOptimal p d' t ∧ firstPair t = x) := by
  obtain ⟨σs, hs⟩ := exists_leader d
  obtain ⟨σs', hs'⟩ := exists_leader d'
  exact (locality hp hp1 hd hd' hw σs σs' hs hs').2.2 x rfl

end NoisyTournament.P1
