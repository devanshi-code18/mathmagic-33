import MM33Q3.LERule

/-!
# Q3 Part 11: LE's minimum-adjacent-margin rule for any number of players — the guess is a
maximum-likelihood order

A port of LE's rule (`LE.Ranking`, `lean/exponents/LE/Ranking.lean`) to the shared model for
general `K ≥ 2`, with an arbitrary valid choice of the minimum adjacent pair. Main results:
`leK_pathProb_le`: along every outcome path, the rule's final order maximizes the likelihood
`P(path | σ)` over all orders `σ` (for `p ≥ 1/2`); so the rule's only possible loss against the
optimum is in the choice of games, never in the guess.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MM33Q3.LK

open NoisyTournament Finset

variable {K : ℕ}

abbrev PairK (K : ℕ) := {e : Fin K × Fin K // e.1 < e.2}
abbrev OrdK (K : ℕ) := Equiv.Perm (Fin K)

structure St (K : ℕ) where
  order : OrdK K
  score : PairK K → ℤ

def St.initial (K : ℕ) : St K := ⟨Equiv.refl _, fun _ => 0⟩

/-- `o` ranks `e.1` above `e.2` -/
def honest (o : OrdK K) (e : PairK K) : Bool := decide (o e.val.1 < o e.val.2)

def Adjacent (o : OrdK K) (e : PairK K) : Prop :=
  (o e.val.1).val + 1 = (o e.val.2).val ∨ (o e.val.2).val + 1 = (o e.val.1).val

instance (o : OrdK K) (e : PairK K) : Decidable (Adjacent o e) :=
  inferInstanceAs (Decidable (_ + 1 = _ ∨ _ + 1 = _))

lemma exists_adjacent (hK : 2 ≤ K) (o : OrdK K) : ∃ e, Adjacent o e := by
  let x := o.symm ⟨0, by omega⟩
  let y := o.symm ⟨1, by omega⟩
  have hx : (o x).val = 0 := by simp [x]
  have hy : (o y).val = 1 := by simp [y]
  have hne : x ≠ y := by intro h; rw [h, hy] at hx; omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨⟨(x, y), h⟩, Or.inl (by change (o x).val + 1 = (o y).val; omega)⟩
  · exact ⟨⟨(y, x), h⟩, Or.inr (by change (o x).val + 1 = (o y).val; omega)⟩

lemma exists_min_adjacent (hK : 2 ≤ K) (s : St K) : ∃ e, Adjacent s.order e ∧
    ∀ f, Adjacent s.order f → (s.score e).natAbs ≤ (s.score f).natAbs := by
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (Adjacent s.order))
    (fun q => (s.score q).natAbs) (by
      obtain ⟨e, he⟩ := exists_adjacent hK s.order
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  exact ⟨e, (Finset.mem_filter.mp he).2,
    fun f hf => hmin f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)⟩

/-- LE's choice (`LE.Ranking.query`) -/
noncomputable def query (hK : 2 ≤ K) (s : St K) : PairK K :=
  Classical.choose (exists_min_adjacent hK s)

def swapPair (o : OrdK K) (e : PairK K) : OrdK K := o.trans (Equiv.swap (o e.val.1) (o e.val.2))

/-- LE's update: `z = true` means `e.1` wins -/
def next (s : St K) (e : PairK K) (z : Bool) : St K where
  order := if s.score e = 0 ∧ z ≠ honest s.order e then swapPair s.order e else s.order
  score f := s.score f + if e = f then (if z then 1 else -1) else 0

/-- LE's rule as a shared-model strategy, for any choice `sel` of the queried pair -/
def tree (sel : St K → PairK K) : (n : ℕ) → St K → Strategy K (OrdK K) n
  | 0, s => .leaf s.order
  | n + 1, s => .game (sel s).val.1 (sel s).val.2 (sel s).prop.ne
      (tree sel n (next s (sel s) true)) (tree sel n (next s (sel s) false))

/-- LE's minimum-adjacent-margin ranking rule (LE's own tie-breaking) -/
noncomputable def leRankingK (hK : 2 ≤ K) (N : ℕ) : Strategy K (OrdK K) N :=
  tree (query hK) N (St.initial K)

/-! ### consistency (LE's `Consistent`, ported) -/

def Consistent (s : St K) : Prop := ∀ e, if honest s.order e then 0 ≤ s.score e else s.score e ≤ 0

private lemma swap_lt_only (o : OrdK K) (e f : PairK K) (he : Adjacent o e) :
    ((swapPair o e) f.val.1 < (swapPair o e) f.val.2) ↔
      if e = f then ¬o f.val.1 < o f.val.2 else o f.val.1 < o f.val.2 := by
  have he' : o e.val.1 ≠ o e.val.2 := o.injective.ne e.prop.ne
  have hf' : o f.val.1 ≠ o f.val.2 := o.injective.ne f.prop.ne
  have heq : e = f ↔ o e.val.1 = o f.val.1 ∧ o e.val.2 = o f.val.2 := by
    simp [Subtype.ext_iff, Prod.ext_iff]
  have hcr : ¬(e.val.1 = f.val.2 ∧ e.val.2 = f.val.1) := by
    obtain ⟨h₁, h₂⟩ : e.val.1 < e.val.2 ∧ f.val.1 < f.val.2 := ⟨e.prop, f.prop⟩
    rintro ⟨hx, hy⟩
    rw [hx, hy] at h₁
    exact h₁.asymm h₂
  have hcr' : ¬(o e.val.1 = o f.val.2 ∧ o e.val.2 = o f.val.1) := by simpa using hcr
  unfold swapPair
  simp only [Equiv.trans_apply, Equiv.swap_apply_def]
  simp only [heq]
  unfold Adjacent at he
  split_ifs
  all_goals simp only [Fin.lt_def, Fin.ext_iff] at *
  all_goals omega

lemma swap_honest_only (o : OrdK K) (e f : PairK K) (he : Adjacent o e) :
    honest (swapPair o e) f = if e = f then !honest o f else honest o f := by
  have h := swap_lt_only o e f he
  by_cases heq : e = f
  · simp only [ite_eq_left heq] at h ⊢
    unfold honest
    by_cases hlt : o f.val.1 < o f.val.2
    · simp [hlt, h.not.mpr (not_not_intro hlt)]
    · simp [hlt, h.mpr hlt]
  · simp only [ite_eq_right heq] at h ⊢
    unfold honest
    by_cases hlt : o f.val.1 < o f.val.2
    · simp [hlt, h.mpr hlt]
    · simp [hlt, mt h.mp hlt]

lemma consistent_initial (K : ℕ) : Consistent (St.initial K) := by
  intro e; simp [St.initial]

lemma cons_step (b z : Bool) (x : ℤ) (h : if b then 0 ≤ x else x ≤ 0) :
    if (if x = 0 ∧ z ≠ b then !b else b) then 0 ≤ x + (if z then 1 else -1)
      else x + (if z then 1 else -1) ≤ 0 := by
  cases b <;> cases z <;> by_cases hx : x = 0 <;> simp [hx] at h ⊢ <;> omega

lemma consistent_next (s : St K) (hc : Consistent s) (e : PairK K) (ha : Adjacent s.order e)
    (z : Bool) : Consistent (next s e z) := by
  intro f
  have h := hc f
  have hs := swap_honest_only s.order e f ha
  have hord : (next s e z).order = if s.score e = 0 ∧ z ≠ honest s.order e then swapPair s.order e
      else s.order := rfl
  by_cases he : e = f
  · subst f
    simp only [ite_true] at hs
    have hsc : (next s e z).score e = s.score e + (if z then 1 else -1) := by simp [next]
    have hh : honest (next s e z).order e =
        (if s.score e = 0 ∧ z ≠ honest s.order e then !honest s.order e else honest s.order e) := by
      rw [hord]; split_ifs <;> simp [hs]
    rw [hh, hsc]
    exact cons_step _ _ _ h
  · have hsc : (next s e z).score f = s.score f := by simp [next, he]
    rw [hsc, hord]
    split
    · simpa [he, hs] using h
    · exact h

/-! ### the log-likelihood statistic -/

/-- `S_σ = Σ_e ±score(e)` (agreements minus disagreements of `σ` with the net scores) -/
def Sstat (σ : OrdK K) (sc : PairK K → ℤ) : ℤ := ∑ e, if honest σ e then sc e else -sc e

/-- a consistent order maximizes `S` -/
lemma Sstat_le_of_consistent (s : St K) (hc : Consistent s) (σ : OrdK K) :
    Sstat σ s.score ≤ Sstat s.order s.score := by
  unfold Sstat
  apply Finset.sum_le_sum
  intro e _
  have key : ∀ (b1 b2 : Bool) (x : ℤ), (if b2 then 0 ≤ x else x ≤ 0) →
      (if b1 then x else -x) ≤ (if b2 then x else -x) := by
    intro b1 b2 x h; cases b1 <;> cases b2 <;> simp at h ⊢ <;> omega
  exact key _ _ _ (hc e)

/-- the final state along an outcome path -/
def finalSt (sel : St K → PairK K) : (n : ℕ) → St K → (Fin n → Bool) → St K
  | 0, s, _ => s
  | n + 1, s, ω => finalSt sel n (next s (sel s) (ω 0)) (Fin.tail ω)

lemma leafGuess_tree (sel : St K → PairK K) :
    ∀ (n : ℕ) (s : St K) (ω : Fin n → Bool),
      (tree sel n s).leafGuess ω = (finalSt sel n s ω).order := by
  intro n
  induction n with
  | zero => intro s ω; rfl
  | succ n ih =>
    intro s ω
    simp only [tree, Strategy.leafGuess, finalSt]
    cases h : ω 0 <;> simp [ih]

lemma consistent_finalSt (sel : St K → PairK K) (hsel : ∀ s, Adjacent s.order (sel s)) :
    ∀ (n : ℕ) (s : St K) (ω : Fin n → Bool), Consistent s → Consistent (finalSt sel n s ω) := by
  intro n
  induction n with
  | zero => intro s ω h; exact h
  | succ n ih =>
    intro s ω h
    exact ih _ _ (consistent_next s h (sel s) (hsel s) (ω 0))

lemma honest_iff_better (σ : OrdK K) (e : PairK K) : honest σ e = true ↔ Better σ e.val.1 e.val.2 := by
  simp [honest, Better]

lemma better_swap (σ : OrdK K) (e : PairK K) :
    Better σ e.val.2 e.val.1 ↔ ¬Better σ e.val.1 e.val.2 := by
  unfold Better
  have : σ e.val.1 ≠ σ e.val.2 := σ.injective.ne e.prop.ne
  constructor
  · intro h h'; exact absurd (lt_trans h h') (lt_irrefl _)
  · intro h; exact lt_of_le_of_ne (not_lt.mp h) this.symm

lemma Sstat_next (σ : OrdK K) (s : St K) (e : PairK K) (z : Bool) :
    Sstat σ (next s e z).score = Sstat σ s.score +
      (if z then (if honest σ e then 1 else -1) else (if honest σ e then -1 else 1)) := by
  unfold Sstat next
  dsimp only
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e), ← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
  have hrest : ∑ x ∈ Finset.univ.erase e,
      (if honest σ x then s.score x + (if e = x then (if z then 1 else -1) else 0)
        else -(s.score x + (if e = x then (if z then 1 else -1) else 0))) =
      ∑ x ∈ Finset.univ.erase e, (if honest σ x then s.score x else -s.score x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have : e ≠ x := fun h => (Finset.mem_erase.mp hx).1 h.symm
    simp [this]
  rw [hrest]
  cases z <;> cases honest σ e <;> simp <;> ring

/-- **upsets vs `S`.** Along every path: `n − 2·upsets_σ = S_σ(final) − S_σ(start)`. -/
theorem upsets_Sstat (sel : St K → PairK K) (σ : OrdK K) :
    ∀ (n : ℕ) (s : St K) (ω : Fin n → Bool),
      (n : ℤ) - 2 * ((tree sel n s).upsets σ ω : ℤ) =
        Sstat σ (finalSt sel n s ω).score - Sstat σ s.score := by
  intro n
  induction n with
  | zero => intro s ω; simp [tree, Strategy.upsets, finalSt]
  | succ n ih =>
    intro s ω
    have hb := better_swap σ (sel s)
    have hh := honest_iff_better σ (sel s)
    simp only [tree, Strategy.upsets, finalSt]
    cases hz : ω 0
    · simp only [Bool.false_eq_true, ite_false]
      have := ih (next s (sel s) false) (Fin.tail ω)
      rw [Sstat_next] at this
      simp only [Bool.false_eq_true, ite_false] at this
      by_cases hbt : Better σ (sel s).val.1 (sel s).val.2
      · have h1 : honest σ (sel s) = true := hh.mpr hbt
        have h2 : ¬Better σ (sel s).val.2 (sel s).val.1 := fun h => hb.mp h hbt
        simp only [h1, h2, ite_true, ite_false] at this ⊢
        push_cast; linarith
      · have h1 : honest σ (sel s) = false := by
          cases h : honest σ (sel s)
          · rfl
          · exact absurd (hh.mp h) hbt
        have h2 : Better σ (sel s).val.2 (sel s).val.1 := hb.mpr hbt
        simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at this ⊢
        push_cast; linarith
    · simp only [ite_true]
      have := ih (next s (sel s) true) (Fin.tail ω)
      rw [Sstat_next] at this
      simp only [ite_true] at this
      by_cases hbt : Better σ (sel s).val.1 (sel s).val.2
      · have h1 : honest σ (sel s) = true := hh.mpr hbt
        simp only [h1, hbt, ite_true] at this ⊢
        push_cast; linarith
      · have h1 : honest σ (sel s) = false := by
          cases h : honest σ (sel s)
          · rfl
          · exact absurd (hh.mp h) hbt
        simp only [h1, hbt, ite_false, Bool.false_eq_true] at this ⊢
        push_cast; linarith

variable {F : Type*} [Field F]

lemma upsets_le (σ : OrdK K) : ∀ {n : ℕ} (t : Strategy K (OrdK K) n) (ω : Fin n → Bool),
    t.upsets σ ω ≤ n := by
  intro n t
  induction t with
  | leaf g => intro ω; simp [Strategy.upsets]
  | @game m i' j' h' a' b' iha' ihb' =>
    intro ω'
    simp only [Strategy.upsets]
    split_ifs <;> first | (have := iha' (Fin.tail ω'); omega) | (have := ihb' (Fin.tail ω'); omega)

/-- `P(ω | σ) = p^{n − u} (1 − p)^u` with `u` the number of upsets -/
theorem pathProb_eq (p : F) (σ : OrdK K) :
    ∀ {n : ℕ} (t : Strategy K (OrdK K) n) (ω : Fin n → Bool),
      pathProb p σ t ω = p ^ (n - t.upsets σ ω) * (1 - p) ^ (t.upsets σ ω) := by
  intro n t
  induction t with
  | leaf g => intro ω; simp [pathProb, Strategy.upsets]
  | @game n i j h a b iha ihb =>
    intro ω
    have hu := fun (u : Strategy K (OrdK K) n) ω' => upsets_le σ u ω'
    simp only [pathProb, Strategy.upsets, winProb]
    cases hz : ω 0
    · simp only [Bool.false_eq_true, ite_false]
      rw [ihb]
      have := hu b (Fin.tail ω)
      split_ifs with hbt
      · simp only [zero_add]
        rw [show n + 1 - b.upsets σ (Fin.tail ω) = (n - b.upsets σ (Fin.tail ω)) + 1 by omega,
          pow_succ]; ring
      · rw [show n + 1 - (1 + b.upsets σ (Fin.tail ω)) = n - b.upsets σ (Fin.tail ω) by omega,
          show 1 + b.upsets σ (Fin.tail ω) = b.upsets σ (Fin.tail ω) + 1 by omega, pow_succ]; ring
    · simp only [ite_true]
      rw [iha]
      have := hu a (Fin.tail ω)
      split_ifs with hbt
      · simp only [zero_add]
        rw [show n + 1 - a.upsets σ (Fin.tail ω) = (n - a.upsets σ (Fin.tail ω)) + 1 by omega,
          pow_succ]; ring
      · rw [show n + 1 - (1 + a.upsets σ (Fin.tail ω)) = n - a.upsets σ (Fin.tail ω) by omega,
          show 1 + a.upsets σ (Fin.tail ω) = a.upsets σ (Fin.tail ω) + 1 by omega, pow_succ]; ring

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- **MLE guess (any `K`).** For `1/2 ≤ p ≤ 1`, every horizon `N`, every valid choice of the
minimum adjacent pair, every outcome path `ω` and every order `σ`:
`P(ω | σ) ≤ P(ω | guess at ω)`. -/
theorem tree_mle (p : F) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (sel : St K → PairK K)
    (hsel : ∀ s, Adjacent s.order (sel s)) (N : ℕ) (ω : Fin N → Bool) (σ : OrdK K) :
    pathProb p σ (tree sel N (St.initial K)) ω ≤
      pathProb p ((tree sel N (St.initial K)).leafGuess ω) (tree sel N (St.initial K)) ω := by
  set t := tree sel N (St.initial K)
  set fs := finalSt sel N (St.initial K) ω
  have hg : t.leafGuess ω = fs.order := leafGuess_tree sel N _ ω
  rw [hg, pathProb_eq, pathProb_eq]
  have hc := consistent_finalSt sel hsel N (St.initial K) ω (consistent_initial K)
  have hS := Sstat_le_of_consistent fs hc σ
  have h1 := upsets_Sstat sel σ N (St.initial K) ω
  have h2 := upsets_Sstat sel fs.order N (St.initial K) ω
  have h0 : ∀ τ : OrdK K, Sstat τ (St.initial K).score = 0 := by
    intro τ; simp [Sstat, St.initial]
  rw [h0] at h1 h2
  have hu : t.upsets fs.order ω ≤ t.upsets σ ω := by
    have : (t.upsets fs.order ω : ℤ) ≤ t.upsets σ ω := by
      simp only [t, fs] at h1 h2 hS ⊢; linarith
    exact_mod_cast this
  have huσ := upsets_le σ t ω
  set u := t.upsets fs.order ω
  set v := t.upsets σ ω
  have hq0 : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  -- p^(N-v) q^v ≤ p^(N-u) q^u  for u ≤ v ≤ N
  have e1 : p ^ (N - u) = p ^ (N - v) * p ^ (v - u) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (1 - p) ^ v = (1 - p) ^ u * (1 - p) ^ (v - u) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2]
  have h3 : (1 - p) ^ (v - u) ≤ p ^ (v - u) := pow_le_pow_left₀ hq0 hqp _
  have h4 : 0 ≤ p ^ (N - v) * (1 - p) ^ u := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- LE's own rule: its guess is a maximum-likelihood order along every path. -/
theorem leRankingK_mle (hK : 2 ≤ K) (p : F) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    (ω : Fin N → Bool) (σ : OrdK K) :
    pathProb p σ (leRankingK hK N) ω ≤ pathProb p ((leRankingK hK N).leafGuess ω) (leRankingK hK N) ω :=
  tree_mle p hp hp1 (query hK) (fun s => (Classical.choose_spec (exists_min_adjacent hK s)).1) N ω σ

/-! ### Bayes-optimal decoding of its own game tree -/

/-- replace the leaf guesses of a strategy by a function of the outcome path -/
def withGuess {α β : Type} : {n : ℕ} → Strategy K α n → ((Fin n → Bool) → β) → Strategy K β n
  | _, .leaf _, g => .leaf (g (fun i => Fin.elim0 i))
  | _, .game i j h a b, g => .game i j h (withGuess a (fun ω => g (Fin.cons true ω)))
      (withGuess b (fun ω => g (Fin.cons false ω)))

lemma pathProb_withGuess {α β : Type} (p : F) (σ : OrdK K) :
    ∀ {n : ℕ} (t : Strategy K α n) (g : (Fin n → Bool) → β) (ω : Fin n → Bool),
      pathProb p σ (withGuess t g) ω = pathProb p σ t ω := by
  intro n t
  induction t with
  | leaf a => intro g ω; rfl
  | @game n i j h a b iha ihb =>
    intro g ω
    simp only [withGuess, pathProb]
    rw [iha, ihb]

lemma leafGuess_withGuess {α β : Type} :
    ∀ {n : ℕ} (t : Strategy K α n) (g : (Fin n → Bool) → β) (ω : Fin n → Bool),
      (withGuess t g).leafGuess ω = g ω := by
  intro n t
  induction t with
  | leaf a => intro g ω; simp only [withGuess, Strategy.leafGuess]; congr 1; funext i; exact Fin.elim0 i
  | @game n i j h a b iha ihb =>
    intro g ω
    simp only [withGuess, Strategy.leafGuess]
    cases hz : ω 0
    · simp only [Bool.false_eq_true, ite_false]
      rw [ihb]; congr 1; rw [← hz]; exact Fin.cons_self_tail ω
    · simp only [ite_true]
      rw [iha]; congr 1; rw [← hz]; exact Fin.cons_self_tail ω

/-- ranking success as a sum over paths of the likelihood of the guess -/
lemma successR_eq_sum {N : ℕ} (p : F) (t : Strategy K (OrdK K) N) :
    successR p t = ((Nat.factorial K : ℕ) : F)⁻¹ * ∑ ω : Fin N → Bool, pathProb p (t.leafGuess ω) t ω := by
  unfold successR success
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (t.leafGuess ω)]
  · have : RankCorrect (t.leafGuess ω) (t.leafGuess ω) := rfl
    simp only [this, ↓reduceIte]
  · intro b _ hb
    have : ¬RankCorrect (t.leafGuess ω) b := fun h => hb h.symm
    simp only [this, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **LE's rule decodes its own game tree optimally (any `K`).** Replacing the guesses of LE's
rule by any other function of the outcome path cannot increase the ranking success
probability: any loss of LE's rule against the optimum comes only from its choice of games. -/
theorem leRankingK_decoding_optimal (hK : 2 ≤ K) (p : F) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    (g : (Fin N → Bool) → OrdK K) :
    successR p (withGuess (leRankingK hK N) g) ≤ successR p (leRankingK hK N) := by
  rw [successR_eq_sum, successR_eq_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro ω _
  rw [leafGuess_withGuess, pathProb_withGuess]
  exact leRankingK_mle hK p hp hp1 N ω (g ω)

end MM33Q3.LK
