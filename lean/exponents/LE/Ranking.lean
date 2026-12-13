module

public import LE.RankingTilt

@[expose] public section

noncomputable section

namespace LE.Ranking

structure State (K : ℕ) where
  order : Order K
  score : Pair K → ℤ

variable {K : ℕ}

def initial (K : ℕ) : State K := ⟨Equiv.refl _, fun _ => 0⟩

def Adjacent (o : Order K) (e : Pair K) : Prop :=
  (o e.val.1).val+1 = (o e.val.2).val ∨ (o e.val.2).val+1 = (o e.val.1).val

instance (o : Order K) (e : Pair K) : Decidable (Adjacent o e) :=
  inferInstanceAs (Decidable (_+1=_ ∨ _+1=_))

lemma exists_adjacent (hK : 2 ≤ K) (o : Order K) : ∃ e, Adjacent o e := by
  let x := o.symm ⟨0, by omega⟩
  let y := o.symm ⟨1, by omega⟩
  have hx : (o x).val = 0 := by simp [x]
  have hy : (o y).val = 1 := by simp [y]
  have hne : x ≠ y := by intro h; rw [h,hy] at hx; omega
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨⟨(x,y),h⟩, Or.inl (by change (o x).val+1=(o y).val; omega)⟩
  · exact ⟨⟨(y,x),h⟩, Or.inr (by change (o x).val+1=(o y).val; omega)⟩

lemma exists_min_adjacent (hK : 2 ≤ K) (s : State K) : ∃ e, Adjacent s.order e ∧
    ∀ f, Adjacent s.order f → (s.score e).natAbs ≤ (s.score f).natAbs := by
  obtain ⟨e,he,hmin⟩ := Finset.exists_min_image (Finset.univ.filter (Adjacent s.order))
    (fun q => (s.score q).natAbs) (by
      obtain ⟨e,he⟩ := exists_adjacent hK s.order
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)
  exact ⟨e,(Finset.mem_filter.mp he).2,fun f hf => hmin f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩

def query (hK : 2 ≤ K) (s : State K) : Pair K := Classical.choose (exists_min_adjacent hK s)

def swapPair (o : Order K) (e : Pair K) : Order K := o.trans (Equiv.swap (o e.val.1) (o e.val.2))

def next (s : State K) (e : Pair K) (z : Bool) : State K where
  order := if s.score e = 0 ∧ z ≠ honest s.order e then swapPair s.order e else s.order
  score f := s.score f + if e=f then (if z then 1 else -1) else 0

def tree (hK : 2 ≤ K) : (n : ℕ) → State K → Strategy K n (Order K)
  | 0, s => .leaf s.order
  | n+1, s =>
    let e := query hK s
    .node e (tree hK n (next s e false)) (tree hK n (next s e true))

/-- T3's minimum adjacent margin strategy. Ties are fixed by a state-only choice. -/
def ranking (hK : 2 ≤ K) (n : ℕ) : NoisyTournament.Strategy K (Order K) n :=
  toShared (tree hK n (initial K))

private lemma swap_lt_only (o : Order K) (e f : Pair K) (he : Adjacent o e) :
    ((swapPair o e) f.val.1 < (swapPair o e) f.val.2) ↔
      if e=f then ¬o f.val.1 < o f.val.2 else o f.val.1 < o f.val.2 := by
  have he' : o e.val.1 ≠ o e.val.2 := o.injective.ne e.prop.ne
  have hf' : o f.val.1 ≠ o f.val.2 := o.injective.ne f.prop.ne
  have heq : e=f ↔ o e.val.1=o f.val.1 ∧ o e.val.2=o f.val.2 := by simp [Subtype.ext_iff,Prod.ext_iff]
  have hcr : ¬(e.val.1=f.val.2 ∧ e.val.2=f.val.1) := by
    obtain ⟨h₁,h₂⟩ : e.val.1 < e.val.2 ∧ f.val.1 < f.val.2 := ⟨e.prop,f.prop⟩
    rintro ⟨hx,hy⟩
    rw [hx,hy] at h₁
    exact h₁.asymm h₂
  have hcr' : ¬(o e.val.1=o f.val.2 ∧ o e.val.2=o f.val.1) := by simpa using hcr
  unfold swapPair
  simp only [Equiv.trans_apply, Equiv.swap_apply_def]
  simp only [heq]
  unfold Adjacent at he
  split_ifs
  all_goals simp only [Fin.lt_def, Fin.ext_iff] at *
  all_goals omega

theorem swap_honest_only (o : Order K) (e f : Pair K) (he : Adjacent o e) :
    honest (swapPair o e) f = if e=f then !honest o f else honest o f := by
  have h := swap_lt_only o e f he
  by_cases heq : e=f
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

def Consistent (s : State K) : Prop := ∀ e,
  if honest s.order e then 0 ≤ s.score e else s.score e ≤ 0

theorem initial_consistent (K : ℕ) : Consistent (initial K) := by
  intro e
  simp [initial]

theorem next_consistent (s : State K) (hc : Consistent s) (e : Pair K)
    (ha : Adjacent s.order e) (z : Bool) : Consistent (next s e z) := by
  intro f
  have h := hc f
  have hs := swap_honest_only s.order e f ha
  unfold next
  dsimp only
  by_cases he : e=f
  · subst f
    cases hn : honest s.order e <;> cases z <;>
      simp [hn] at h <;> simp [hn] <;> (try split_ifs) <;> simp_all <;> omega
  · split
    · simpa [he,hs] using h
    · simpa [he] using h

theorem adjacent_card_le (hK : 2 ≤ K) (o : Order K) :
    (Finset.univ.filter (Adjacent o)).card ≤ K-1 := by
  classical
  let S := Finset.univ.filter (Adjacent o)
  let f (e : Pair K) : Fin (K-1) := if h : Adjacent o e then
    ⟨min (o e.val.1).val (o e.val.2).val, by
      rcases h with h|h <;> omega⟩ else ⟨0, by omega⟩
  have hinj : (S : Set (Pair K)).InjOn f := by
    intro e he e' he' hEq
    have he₁ := (Finset.mem_filter.mp he).2
    have he₂ := (Finset.mem_filter.mp he').2
    have hh := congrArg Fin.val hEq
    simp only [f, dite_eq_left he₁, dite_eq_left he₂] at hh
    have hcast : ((o e.val.1).val=(o e'.val.1).val ∧ (o e.val.2).val=(o e'.val.2).val) ∨
        ((o e.val.1).val=(o e'.val.2).val ∧ (o e.val.2).val=(o e'.val.1).val) := by
      unfold Adjacent at he₁ he₂
      omega
    rcases hcast with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · apply Subtype.ext
      exact Prod.ext (o.injective (Fin.ext h₁)) (o.injective (Fin.ext h₂))
    · have hx := o.injective (Fin.ext h₁)
      have hy := o.injective (Fin.ext h₂)
      have h := e.prop
      rw [hx,hy] at h
      exact False.elim (h.asymm e'.prop)
  simpa [S] using Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (K-1)))) f
    (fun _ _ => Finset.mem_univ _) hinj

/-- Distinct total orders have a disagreement at some adjacency of the first. -/
theorem exists_adjacent_inversion (hK : 2 ≤ K) (o σ : Order K) (hneq : o ≠ σ) :
    ∃ e, Adjacent o e ∧ honest o e ≠ honest σ e := by
  cases K with
  | zero => omega
  | succ k =>
      by_contra! h
      let c := o.symm.trans σ
      have hc : StrictMono c := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        let x := o.symm i.castSucc
        let y := o.symm i.succ
        have hx : o x = i.castSucc := by simp [x]
        have hy : o y = i.succ := by simp [y]
        have hxy : o x < o y := by rw [hx,hy]; exact Fin.castSucc_lt_succ
        have hne : x ≠ y := fun he => hxy.ne (congrArg o he)
        change σ x < σ y
        rcases lt_or_gt_of_ne hne with hl|hl
        · let e : Pair (k+1) := ⟨(x,y),hl⟩
          have ha : Adjacent o e := Or.inl (by change (o x).val+1=(o y).val; rw [hx,hy]; rfl)
          have hb := h e ha
          simpa [honest,e,hxy] using hb.symm
        · let e : Pair (k+1) := ⟨(y,x),hl⟩
          have ha : Adjacent o e := Or.inr (by change (o x).val+1=(o y).val; rw [hx,hy]; rfl)
          have hb := h e ha
          have hs : ¬σ y < σ x := by simpa [honest,e,not_lt_of_gt hxy] using hb.symm
          exact lt_of_le_of_ne (le_of_not_gt hs) (σ.injective.ne hne)
      let d : Fin (k+1) ≃o Fin (k+1) := ⟨c, hc.le_iff_le⟩
      apply hneq
      apply Equiv.ext
      intro x
      have hh := Fin.coe_orderIso_apply d (o x)
      change (σ (o.symm (o x))).val = (o x).val at hh
      simp at hh
      exact Fin.ext hh.symm

end LE.Ranking
