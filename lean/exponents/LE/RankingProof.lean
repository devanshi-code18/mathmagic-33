module

public import LE.Excursion

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE.Ranking
variable {K : ℕ}

private lemma query_spec (hK : 2 ≤ K) (s : State K) : Adjacent s.order (query hK s) ∧
    ∀ f, Adjacent s.order f → (s.score (query hK s)).natAbs ≤ (s.score f).natAbs :=
  Classical.choose_spec (exists_min_adjacent hK s)

private def stateAt (hK : 2 ≤ K) : {n : ℕ} → State K → Path n → Fin (n+1) → State K
  | 0, s, _, _ => s
  | _n+1, s, z, j => Fin.cases s (fun i => stateAt hK (next s (query hK s) (z 0)) (Fin.tail z) i) j

private lemma guess_last {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) :
    (tree hK n s).guess z = (stateAt hK s z (Fin.last n)).order := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [show Fin.last (n+1) = (Fin.last n).succ by rfl]
      cases hz : z 0 <;> simp only [tree, Tree.guess, stateAt, hz, Bool.false_eq_true, ↓reduceIte,
        Fin.cases_succ, ih]

private lemma state_zero {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) :
    stateAt hK s z 0 = s := by cases n <;> rfl

private lemma state_succ {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) (j : Fin n) :
    stateAt hK s z j.succ = next (stateAt hK s z j.castSucc)
        (query hK (stateAt hK s z j.castSucc)) (z j) := by
  induction n generalizing s with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [show (0 : Fin (n+1)).castSucc = 0 by apply Fin.ext; rfl, state_zero]
        simp only [stateAt, Fin.cases_succ, state_zero]
      · have hcast : i.succ.castSucc = i.castSucc.succ := by apply Fin.ext; rfl
        simpa only [hcast, stateAt, Fin.cases_succ, Fin.tail] using
          ih (next s (query hK s) (z 0)) (Fin.tail z) i

private lemma play_eq_query {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) (j : Fin n) :
    (tree hK n s).play z j = query hK (stateAt hK s z j.castSucc) := by
  induction n generalizing s with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · have hcast : i.succ.castSucc = i.castSucc.succ := by apply Fin.ext; rfl
        cases hz : z 0 <;> simp only [tree, Tree.play, stateAt, hcast, Fin.cases_succ,
          Bool.false_eq_true, ↓reduceIte, hz, ih]

private lemma state_consistent {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) (hc : Consistent s) :
    ∀ j, Consistent (stateAt hK s z j) := by
  induction n generalizing s with
  | zero => intro j; exact hc
  | succ n ih =>
      intro j
      refine Fin.cases hc (fun i => ?_) j
      exact ih (next s (query hK s) (z 0)) (Fin.tail z)
        (next_consistent s hc _ (query_spec hK s).1 _) i

private def oriented (σ : Order K) (e : Pair K) (x : ℤ) : ℤ := if honest σ e then x else -x
private def signed (σ : Order K) (e : Pair K) (o : Bool) : ℤ := if o = honest σ e then 1 else -1

private lemma oriented_abs (σ : Order K) (e : Pair K) (x : ℤ) :
    (oriented σ e x).natAbs = x.natAbs := by unfold oriented; split <;> simp

private lemma oriented_next (σ : Order K) (s : State K) (e f : Pair K) (o : Bool) :
    oriented σ f ((next s e o).score f) = oriented σ f (s.score f) + if e=f then signed σ e o else 0 := by
  by_cases h : e=f
  · subst f
    cases hh : honest σ e <;> cases o <;> simp [oriented,signed,next,hh] <;> ring
  · simp [h,next]

private def pathTrace {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N) : Trace (Pair K) K N := by
  let s (t : ℕ) := stateAt hK (initial K) z ⟨min t N,by omega⟩
  let e (t : ℕ) := query hK (s t)
  let inc (t : ℕ) := if h : t<N then signed σ (e t) (z ⟨t,h⟩) else 1
  have hstep (j : ℕ) (hj : j<N) : s (j+1) = next (s j) (e j) (z ⟨j,hj⟩) := by
    have h := state_succ hK (initial K) z ⟨j,hj⟩
    simpa [s,e,min_eq_left hj.le,min_eq_left (show j+1≤N by omega)] using h
  refine ⟨(fun t f => oriented σ f ((s t).score f)),e,inc,
    (fun t => Finset.univ.filter (Adjacent (s t).order)),(fun t => ((s t).score (e t)).natAbs),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro f
    have h : s 0 = initial K := by cases N <;> rfl
    simp [h,initial,oriented]
  · intro j hj f
    rw [hstep j hj, oriented_next]
    simp [inc,hj]
  · intro j hj
    simp only [inc,dite_eq_left hj,signed]
    split <;> simp
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(query_spec hK (s j)).1⟩
  · intro j _
    rw [oriented_abs]
  · intro j _ f hf
    rw [oriented_abs]
    exact (query_spec hK (s j)).2 f (Finset.mem_filter.mp hf).2
  · intro j _
    refine ⟨e j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(query_spec hK (s j)).1⟩,oriented_abs _ _ _⟩
  · intro j hj hm
    rw [hstep j hj]
    have hm' : (s j).score (e j) ≠ 0 := by
      intro h; rw [h] at hm; exact Nat.lt_irrefl 0 hm
    simp [next,hm']
  · intro j _
    exact adjacent_card_le hK (s j).order

private lemma pathTrace_query {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N) (j : Fin N) :
    (pathTrace hK σ z).query j.val = (tree hK N (initial K)).play z j := by
  rw [play_eq_query]
  simp only [pathTrace, min_eq_left j.isLt.le]
  rfl

private lemma pathTrace_inc {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N) (j : Fin N) :
    ((pathTrace hK σ z).inc j.val : ℝ) = sign (honest σ ((tree hK N (initial K)).play z j)) (z j) := by
  rw [← pathTrace_query hK σ]
  simp only [pathTrace,dite_eq_left j.isLt,signed,sign]
  split <;> norm_num

private lemma pathTrace_error {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N)
    (hbad : (tree hK N (initial K)).guess z ≠ σ) :
    ∃ e∈(pathTrace hK σ z).adj N, (pathTrace hK σ z).r N e ≤ 0 := by
  let s := stateAt hK (initial K) z (Fin.last N)
  have hbad' : s.order ≠ σ := by rwa [guess_last] at hbad
  have hs := state_consistent hK (initial K) z (initial_consistent K) (Fin.last N)
  obtain ⟨e,ha,he⟩ := exists_adjacent_inversion hK s.order σ hbad'
  have hl : (⟨N, Nat.lt_succ_self N⟩ : Fin (N+1)) = Fin.last N := by apply Fin.ext; rfl
  refine ⟨e,?_,?_⟩
  · simpa [pathTrace,hl,s] using ha
  · have h := hs e
    change (if honest s.order e then 0 ≤ s.score e else s.score e ≤ 0) at h
    simp only [pathTrace,min_self,hl]
    change oriented σ e (s.score e) ≤ 0
    cases h₁ : honest s.order e <;> cases h₂ : honest σ e <;> simp_all [oriented]

private lemma record_increment {N : ℕ} {A : Type*} (t : Strategy K N A) (σ : Order K) (z : Path N)
    (j : Fin N) (e : Pair K) : recordAt t σ z (j.val+1) e = recordAt t σ z j.val e +
      (if t.play z j=e then sign (honest σ e) (z j) else 0) := by
  classical
  unfold recordAt
  let f (i : Fin N) := if t.play z i=e then sign (honest σ e) (z i) else 0
  have h (i : Fin N) : (if i.val<j.val+1 ∧ t.play z i=e then sign (honest σ e) (z i) else 0) =
      (if i.val<j.val ∧ t.play z i=e then sign (honest σ e) (z i) else 0) + if i=j then f i else 0 := by
    by_cases hi : i=j
    · subst i; simp [f]
    · have he : i.val ≠ j.val := fun h => hi (Fin.ext h)
      have hlt : i.val<j.val+1 ↔ i.val<j.val := by omega
      simp [hi,hlt]
  simp_rw [h,Finset.sum_add_distrib]
  simp [f]

private lemma pathTrace_records {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N) (e : Pair K) :
    ∀ j≤N, ((pathTrace hK σ z).r j e:ℝ) = recordAt (tree hK N (initial K)) σ z j e := by
  let tr := pathTrace hK σ z
  intro j
  induction j with
  | zero => intro _; rw [show (pathTrace hK σ z).r 0 e=0 from tr.start e]; simp [recordAt]
  | succ j ih =>
    intro hN
    have hj : j<N := by omega
    let i : Fin N := ⟨j,hj⟩
    rw [tr.step j hj e,Int.cast_add,ih (by omega),record_increment _ _ _ i, ← pathTrace_query hK σ z i]
    change recordAt _ _ _ j e + ↑(if tr.query j=e then tr.inc j else 0) =
      recordAt _ _ _ j e + (if tr.query j=e then sign (honest σ e) (z i) else 0)
    by_cases h : tr.query j=e
    · simp only [ite_eq_left h]
      have hi := pathTrace_inc hK σ z i
      rw [← pathTrace_query hK σ z i] at hi
      change (tr.inc j:ℝ) = sign (honest σ (tr.query j)) (z i) at hi
      rw [hi,h]
    · simp [h]

private lemma total_record_sum {N : ℕ} {A : Type*} (t : Strategy K N A) (σ : Order K) (z : Path N) :
    ∑ e, recordAt t σ z N e = ∑ j : Fin N, sign (honest σ (t.play z j)) (z j) := by
  classical
  unfold recordAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.isLt]

private lemma record_between {N : ℕ} {A : Type*} (t : Strategy K N A) (σ : Order K) (z : Path N)
    (s u : ℕ) (h : s≤u) (e : Pair K) :
    recordAt t σ z u e-recordAt t σ z s e =
      ∑ j : Fin N, if s≤j.val ∧ j.val<u ∧ t.play z j=e then sign (honest σ (t.play z j)) (z j) else 0 := by
  classical
  unfold recordAt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_or_ge j.val s with hs|hs
  · have hu : j.val<u := hs.trans_le h
    have hs' : ¬s≤j.val := not_le_of_gt hs
    by_cases he : t.play z j=e <;> simp [he,hs,hs',hu]
  · have hs' : ¬j.val<s := not_lt_of_ge hs
    by_cases he : t.play z j=e <;> by_cases hu : j.val<u <;> simp [he,hs,hs',hu]

private lemma interval_cover {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N)
    (hbad : (tree hK N (initial K)).guess z ≠ σ) :
    ∃ g : IntervalSchedule K N, (tree hK N (initial K)).score (signScore σ (intervalWeights (1/(K:ℝ)) g)) z ≤
      1/(K:ℝ)*(Fintype.card (Pair K)-1:ℕ) := by
  classical
  let t := tree hK N (initial K)
  let tr := pathTrace hK σ z
  let e₀ : Pair K := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change (0:ℕ)<1; omega⟩
  let _ : Nonempty (Pair K) := ⟨e₀⟩
  obtain ⟨B,w,lo,hi,hB,hEnds,hDisj,hTotal⟩ := disjoint_excursions tr hK (pathTrace_error hK σ z hbad)
  let a : ℝ := 1/(K:ℝ)
  let L := Fintype.card (Pair K)
  let V := {x : ℕ // x∈B}
  have hc : Fintype.card V ≤ L := by simpa [V,L] using hB
  let idx (v : V) : Fin L := Fin.castLE hc ((Fintype.equivFin V) v)
  have hidx : Function.Injective idx := (Fin.castLE_injective hc).comp (Fintype.equivFin V).injective
  let pairInt (v : V) : Pair K × Fin (N+1) × Fin (N+1) :=
    (w v.val, ⟨lo v.val,by have := hEnds v.val v.prop; omega⟩, ⟨hi v.val,by have := hEnds v.val v.prop; omega⟩)
  let g : IntervalSchedule K N := fun i => if h : ∃ v : V, idx v=i then some (pairInt (Classical.choose h)) else none
  let hit (v : ℕ) (j : Fin N) := lo v ≤ j.val ∧ j.val < hi v ∧ t.play z j = w v
  have hHit (j : Fin N) : (∃ i, covers (g i) j (t.play z j)) ↔ ∃ v∈B, hit v j := by
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : ∃ v : V, idx v=i
      · let v := Classical.choose h
        have hg : g i = some (pairInt v) := by simp [g,h,v]
        rw [hg] at hi
        obtain ⟨hEq,hl,hr⟩ := hi
        exact ⟨v.val,v.prop,hl,hr,hEq.symm⟩
      · simp [g,h,covers] at hi
    · rintro ⟨v,hv,hJ⟩
      let x : V := ⟨v,hv⟩
      have hx : ∃ y : V, idx y=idx x := ⟨x,rfl⟩
      have heq : Classical.choose hx = x := hidx (Classical.choose_spec hx)
      refine ⟨idx x,?_⟩
      have hg : g (idx x) = some (pairInt x) := by simp [g,hx,heq]
      rw [hg]
      exact ⟨hJ.2.2.symm,hJ.1,hJ.2.1⟩
  have hNodup {j : Fin N} {v v' : ℕ} (hv : v∈B) (hv' : v'∈B) (h₁ : hit v j) (h₂ : hit v' j) : v=v' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hh := hDisj v hv v' hv' h (h₁.2.2.symm.trans h₂.2.2)
      have hx := h₁.2.1
      have hy := h₂.1
      omega
    · have hh := hDisj v' hv' v hv h (h₂.2.2.symm.trans h₁.2.2)
      have hx := h₂.2.1
      have hy := h₁.1
      omega
  let sgn (j : Fin N) := sign (honest σ (t.play z j)) (z j)
  have hSum (j : Fin N) : (if ∃ v∈B, hit v j then sgn j else 0) =
      ∑ v∈B, (if hit v j then sgn j else 0) := by
    by_cases h : ∃ v∈B, hit v j
    · obtain ⟨v,hv,hj⟩ := h
      rw [ite_eq_left (show ∃ v∈B, hit v j from ⟨v,hv,hj⟩)]
      symm
      rw [Finset.sum_eq_single_of_mem v hv (fun v' hv' hne => by
        have hh : ¬hit v' j := fun he => hne (hNodup hv' hv he hj)
        simp [hh]),ite_eq_left hj]
    · rw [ite_eq_right h]
      symm
      exact Finset.sum_eq_zero (fun v hv => ite_eq_right (fun he => h ⟨v,hv,he⟩))
  have hE : t.score (signScore σ (intervalWeights a g)) z =
      a*(∑ e,recordAt t σ z N e) + ((1-a)-a)*(∑ v∈B,(recordAt t σ z (hi v) (w v)-recordAt t σ z (lo v) (w v))) := by
    rw [score_eq_sum,total_record_sum]
    have hq (j : Fin N) : signScore σ (intervalWeights a g) j (t.play z j) (z j) =
        a*sgn j + ((1-a)-a)*(if ∃ v∈B, hit v j then sgn j else 0) := by
      unfold signScore intervalWeights
      simp only [hHit]
      change (if ∃ v∈B,hit v j then 1-a else a)*sgn j = _
      split <;> ring
    simp_rw [hq,hSum,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := B)]
    congr 2
    apply Finset.sum_congr rfl
    intro v hv
    exact (record_between t σ z (lo v) (hi v) (hEnds v hv).1.le (w v)).symm
  refine ⟨g,?_⟩
  change t.score (signScore σ (intervalWeights a g)) z ≤ a*(L-1:ℕ)
  rw [hE]
  have hBound : (∑ e, (tr.r N e:ℝ)) + (↑(K-2:ℕ):ℝ)*
      (∑ v∈B,((tr.r (hi v) (w v):ℝ)-(tr.r (lo v) (w v):ℝ))) ≤ (↑(L-1:ℕ):ℝ) := by exact_mod_cast hTotal
  have hR (j : ℕ) (hj : j≤N) (e : Pair K) : (tr.r j e:ℝ) = recordAt t σ z j e := pathTrace_records hK σ z e j hj
  have hsum : (∑ v∈B,((tr.r (hi v) (w v):ℝ)-(tr.r (lo v) (w v):ℝ))) =
      ∑ v∈B,(recordAt t σ z (hi v) (w v)-recordAt t σ z (lo v) (w v)) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hh := hEnds v hv
    rw [hR _ hh.2,hR _ (hh.1.le.trans hh.2)]
  simp_rw [hsum,hR N le_rfl] at hBound
  have hbal : (1-a)-a = a*(K-2:ℕ) := by
    rw [Nat.cast_sub hK]
    have hk : (K:ℝ) ≠ 0 := by positivity
    dsimp [a]
    field_simp
    ring
  rw [hbal,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left hBound (by positivity [a])

/-- Conditional on each true order, the horizon-free minimum adjacent margin
ranking rule achieves the sharp Chernoff exponent, with an explicit polynomial. -/
theorem ranking_conditional_upper {N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (σ : Order K) :
    conditionalError p σ (tree hK N (initial K)) id ≤
      ((1+Fintype.card (Pair K)*(N+1)^2)^(Fintype.card (Pair K)) : ℕ) *
      Real.exp (logOdds p * (1/(K:ℝ)*(Fintype.card (Pair K)-1 : ℕ))) *
      Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) :=
  conditionalError_le_of_interval_cover hK hp hp' σ _ id (fun z => interval_cover hK σ z)

/-- The explicit ranking rule's Bayes error bound in the shared model. -/
theorem ranking_error_upper {N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    1 - NoisyTournament.successR p (ranking hK N) ≤
      ((1+Fintype.card (Pair K)*(N+1)^2)^(Fintype.card (Pair K)) : ℕ) *
      Real.exp (logOdds p * (1/(K:ℝ)*(Fintype.card (Pair K)-1 : ℕ))) *
      Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) := by
  rw [← ranking_success_normalize, ranking, normalize_toShared, ← error_eq_one_sub_success]
  unfold error
  apply (div_le_iff₀ (by positivity : (0:ℝ) < K.factorial)).mpr
  calc
    _ ≤ ∑ σ : Order K, _ := Finset.sum_le_sum (fun σ _ => ranking_conditional_upper hK hp hp' σ)
    _ = _ := by simp [Fintype.card_perm,mul_comm]

end LE.Ranking
