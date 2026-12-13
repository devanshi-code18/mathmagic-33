import MM33LC.Margins
import MM33LC.Positive

/-! Soundness of the sign-mask abstraction. No optimality of the tie-breaking
or the zero-query search is assumed: the local certificate inequalities suffice. -/
namespace MM33LC.MaskStrategy

open Margins
variable {d : ℕ}

def HasCredit (label : Mask d → Option ℤ) (m : Mask d) (n : ℤ) : Prop :=
  ∃ g, label m = some g ∧ n ≤ g

def Exit (label : Mask d → Option ℤ) (m : Mask d) (g : ℤ) (r : Positive.Priority d) : Prop :=
  ∀ i : Fin d, HasCredit label (m.erase (normAdj i)) (g + (r i).val - d)

def ZeroMove (label : Mask d → Option ℤ) (m : Mask d) (g : ℤ)
    (q : Pair d) (ρ : Order (d+1)) : Prop :=
  q ∉ m ∧
  (∀ p : Pair d, p ∈ m → ρ.symm p.val.1 < ρ.symm p.val.2) ∧
  ρ.symm q.val.2 < ρ.symm q.val.1 ∧
  HasCredit label (insert q m) (g+1) ∧ HasCredit label (orient ρ (insert q m)) (g+1)

/-- Only the labeled masks and their outgoing transitions need to be checked. -/
structure Rules (d : ℕ) (limit : ℤ) where
  label : Mask d → Option ℤ
  start : HasCredit label ∅ 0
  pos : ∀ m g, label m = some g → IsPositive m → g ≤ limit ∧ ∃ r, Exit label m g r
  zero : ∀ m g, label m = some g → ¬ IsPositive m → g < limit ∧ ∃ q ρ, ZeroMove label m g q ρ

variable {L : ℤ}

inductive Good (R : Rules d L) : State d → Prop where
  | zero (s : State d) (hz : ¬IsPositive (mask s)) (hc : HasCredit R.label (mask s) (budget s)) : Good R s
  | positive (s : State d) (g : ℤ) (rank : Positive.Priority d) (b : Positive.Block d)
      (row : R.label (mask s) = some g) (hp : IsPositive (mask s))
      (hx : Exit R.label (mask s) g rank) (valid : Positive.Valid rank b)
      (current : b.now = adj s) (bound : budget s ≤ g + Positive.drift b) : Good R s

private theorem enter (R : Rules d L) (s : State d) (hc : HasCredit R.label (mask s) (budget s)) : Good R s := by
  by_cases hp : IsPositive (mask s)
  · obtain ⟨g, hg, hb⟩ := hc
    obtain ⟨_, rank, hex⟩ := R.pos _ _ hg hp
    exact .positive s g rank (Positive.begin (adj s)) hg hp hex
      (Positive.begin_valid rank ((positive_iff s).mp hp)) rfl (by simpa using hb)
  · exact .zero s hp hc

private theorem init_good (R : Rules d L) : Good R (init d) := by
  apply enter R
  rw [mask_init]
  have hz : budget (init d) = 0 := by simp [budget, init]
  rw [hz]
  exact R.start

private structure Move (R : Rules d L) (s : State d) where
  query : Pair d
  child : Bool → State d
  good : ∀ b, Good R (child b)
  time : ∀ b, (child b).time = s.time + 1
  score : ∀ b σ, Margins.score (child b) σ = Margins.score s σ + (if b = query.answer σ then 0 else 1)

private theorem orient_refl (m : Mask d) : orient (Equiv.refl _) m = m := by ext q; simp

private theorem zero_move (R : Rules d L) (s : State d) (hz : ¬IsPositive (mask s))
    (hc : HasCredit R.label (mask s) (budget s)) : Nonempty (Move R s) := by
  obtain ⟨g,hg,hb⟩ := hc
  obtain ⟨_, q, ρ, hq, hknown, hrev, hyes, hno⟩ := R.zero _ _ hg hz
  let w := Query.rebase s.order q
  let orderFor (b : Bool) := if b = w.answer s.order then Equiv.refl _ else ρ
  let child (b : Bool) := zeroStep s q (orderFor b)
  have tick (b : Bool) : (child b).time = s.time+1 := rfl
  have credit (b : Bool) : budget (child b) = budget s + 1 := by
    simp [child, budget, zeroStep, change]
    ring
  have checkKnown (b : Bool) (p : Pair d) (hp : p ∈ mask s) :
      (orderFor b).symm p.val.1 < (orderFor b).symm p.val.2 := by
    by_cases h : b = w.answer s.order
    · simpa [orderFor, h] using p.property
    · simpa [orderFor, h] using hknown p hp
  have checkAnswer (b : Bool) : w.answer ((orderFor b).trans s.order) = b := by
    by_cases h : b = w.answer s.order
    · simpa [orderFor, h]
    · have hne : w.answer (ρ.trans s.order) ≠ w.answer s.order := by
        intro he
        exact (not_lt_of_gt hrev) ((Query.rebase_agrees s.order ρ q).mp he)
      have he : w.answer (ρ.trans s.order) = b := by
        cases e₁ : w.answer (ρ.trans s.order) <;> cases e₂ : w.answer s.order <;> cases b <;> simp_all
      simpa [orderFor, h] using he
  have good (b : Bool) : Good R (child b) := by
    apply enter R
    have rim : HasCredit R.label (orient (orderFor b) (insert q (mask s))) (g+1) := by
      by_cases h : b = w.answer s.order
      · simpa [orderFor, h, orient_refl] using hyes
      · simpa [orderFor, h] using hno
    obtain ⟨g', hg', hb'⟩ := rim
    refine ⟨g', ?_, ?_⟩
    · change R.label (mask (zeroStep s q (orderFor b))) = some g'
      rw [mask_zero_step]
      exact hg'
    · rw [credit]
      omega
  refine ⟨⟨w,child,good,tick,?_⟩⟩
  intro b σ
  have hzero : s.margin w = 0 := by
    have hh := mt (mem_mask s q).mpr hq
    change ¬0 < s.margin w at hh
    omega
  exact zero_step_score s q (orderFor b) σ b hzero (checkKnown b) (checkAnswer b)

private theorem positive_move (R : Rules d L) (hd : 0 < d) (s : State d) (g : ℤ)
    (rank : Positive.Priority d) (c : Positive.Block d) (row : R.label (mask s) = some g)
    (hp : IsPositive (mask s)) (ex : Exit R.label (mask s) g rank) (valid : Positive.Valid rank c)
    (current : c.now = adj s) (bound : budget s ≤ g + Positive.drift c) : Nonempty (Move R s) := by
  obtain ⟨i, hi⟩ := Positive.exists_least hd c.now rank
  let w := adjacent s.order i
  let confirms (b : Bool) := decide (b = w.answer s.order)
  let child (b : Bool) := posStep s w b
  have hmargin : 0 < s.margin w := (positive_iff s).mp hp i
  have hnow : 0 < c.now i := by rw [current]; exact hmargin
  have he (b : Bool) : child b = change s w (Positive.bump (c.now i) (confirms b))
      (if confirms b then 0 else 1) s.order := by
    have hcur : c.now i = s.margin w := congrFun current i
    by_cases hb : b = w.answer s.order <;> simp [child, posStep, confirms, hb, Positive.bump, hcur]
  have tick (b : Bool) : (child b).time = s.time+1 := by rw [he]; rfl
  have good (b : Bool) : Good R (child b) := by
    let c' := Positive.advance c i (confirms b)
    let v := Positive.bump (c.now i) (confirms b)
    let l := if confirms b then 0 else 1
    have hv : c'.now i = v := by simp [c', v, Positive.advance]
    have hc : child b = change s w v l s.order := he b
    have bc : budget (child b) ≤ g + Positive.drift c' := by
      have hδ := Positive.drift_advance c i hnow (confirms b)
      change Positive.drift c' = _ at hδ
      rw [hc]
      have hb' : budget (change s w v l s.order) = budget s + 1 -
          if confirms b then 0 else (d+1 : ℕ) := by
        cases hh : confirms b <;> simp [budget, change, l, hh] <;> ring
      rw [hb', hδ]
      omega
    have valid' := Positive.advance_valid valid hi (confirms b)
    by_cases hpos : 0 < v
    · have hm : mask (child b) = mask s := by rw [hc]; exact mask_change_same s i v l hpos hmargin
      have hcurr : c'.now = adj (child b) := by
        rw [hc, adj_change]
        simp only [c', Positive.advance, current, v]
      exact .positive _ g rank c' (hm ▸ row) (hm ▸ hp) (hm ▸ ex) valid' hcurr bc
    · have hz : v = 0 := by omega
      have hm : mask (child b) = (mask s).erase (normAdj i) := by
        rw [hc, hz]
        exact mask_change_zero s i l
      obtain ⟨g',hg',hb'⟩ := ex i
      have hδ := Positive.exit_bound valid' i (hv.trans hz)
      change Positive.drift c' ≤ _ at hδ
      apply enter R
      exact ⟨g', hm ▸ hg', by omega⟩
  exact ⟨⟨w, child, good, tick, fun b σ => pos_step_score s w b σ hmargin⟩⟩

private theorem move_exists (R : Rules d L) (hd : 0 < d) (s : State d) (h : Good R s) :
    Nonempty (Move R s) := by
  cases h with
  | zero hz hc => exact zero_move R s hz hc
  | positive g rank b row hp hx valid current bound =>
    exact positive_move R hd s g rank b row hp hx valid current bound

private theorem score_bound (R : Rules d L) {s : State d} (h : Good R s) (σ : Order (d+1))
    (hσ : σ ≠ s.order) : (s.time : ℤ) - (d+1 : ℕ) * (score s σ : ℤ) < L := by
  have hn : (0 : ℤ) ≤ (d+1 : ℕ) := by positivity
  cases h with
  | zero hz hc =>
    obtain ⟨g, hg, hb⟩ := hc
    have hl := (R.zero _ _ hg hz).1
    have hmul := mul_le_mul_of_nonneg_left (show (s.losses : ℤ) ≤ score s σ by exact_mod_cast score_ge_loss s σ) hn
    unfold budget at hb
    linarith
  | positive g rank b row hp _ valid current bound =>
    have hl := (R.pos _ _ row hp).1
    obtain ⟨i, hi⟩ := exists_adj_disagree s.order σ hσ
    have hs := score_ge_adj s σ i hi
    have hn' : 0 < b.now i := by rw [current]; exact (positive_iff s).mp hp i
    have hd := Positive.prefix_bound valid i hn'
    have hsc : (s.losses : ℤ) + b.now i ≤ score s σ := by rw [current]; exact_mod_cast hs
    have hmul := mul_le_mul_of_nonneg_left hsc hn
    unfold budget at bound
    linarith

private abbrev Situation (R : Rules d L) := { s : State d // Good R s }

private noncomputable def move (R : Rules d L) (hd : 0 < d) (s : Situation R) : Move R s.val :=
  Classical.choice (move_exists R hd s.val s.property)

private noncomputable def policy (R : Rules d L) (hd : 0 < d) : ScoredPolicy (d+1) (Situation R) where
  query s := (move R hd s).query
  next s b := ⟨(move R hd s).child b, (move R hd s).good b⟩
  guess s := s.val.order
  score s σ := score s.val σ
  score_step s b σ := (move R hd s).score b σ

/-- Soundness of the mask abstraction: a verified certificate gives an all-budget upper bound. -/
theorem upper (hd : 0 < d) (S : ℕ) (R : Rules d S) (e : ℕ) : N (d+1) e ≤ (d+1) * e + S := by
  let p := policy R hd
  let s₀ : Situation R := ⟨init d, init_good R⟩
  let n := (d+1)*e+S
  apply N_le (t := p.tree n s₀) (p.tree_height n s₀).le
  apply p.guarantee_of_separation
  · exact score_init d
  · intro a σ hσ
    let s := p.final n s₀ a
    have htime : s.val.time = n := by
      have ht := p.final_invariant (fun t x => x.val.time = t) (by
        intro t x b hx
        change ((move R hd x).child b).time = _
        rw [(move R hd x).time, hx]) n 0 s₀ a rfl
      simpa [s] using ht
    have hsep := score_bound R s.property σ hσ
    change e < Margins.score s.val σ
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (d+1) hh
    rw [htime] at hsep
    have hm : ((d+1 : ℕ) : ℤ) * Margins.score s.val σ ≤ ((d+1 : ℕ) : ℤ) * e := by exact_mod_cast hmul
    dsimp [n] at hsep
    push_cast at hsep hm
    linarith

end MM33LC.MaskStrategy
