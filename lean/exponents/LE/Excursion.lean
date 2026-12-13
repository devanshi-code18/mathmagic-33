module

public import LE.Ranking

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE.Ranking

/-- Integer record trace in a fixed true order. Only `0 ≤ t ≤ N` is used.
The active adjacency set is unchanged across any step starting at positive minimum. -/
structure Trace (E : Type*) [DecidableEq E] (K N : ℕ) where
  r : ℕ → E → ℤ
  query : ℕ → E
  inc : ℕ → ℤ
  adj : ℕ → Finset E
  minMargin : ℕ → ℕ
  start : ∀ e, r 0 e = 0
  step : ∀ j < N, ∀ e, r (j+1) e = r j e + if query j=e then inc j else 0
  inc_mem : ∀ j < N, inc j=1 ∨ inc j= -1
  query_mem : ∀ j < N, query j ∈ adj j
  query_min : ∀ j < N, minMargin j=(r j (query j)).natAbs
  min_le : ∀ j ≤ N, ∀ e ∈ adj j, minMargin j ≤ (r j e).natAbs
  min_attain : ∀ j ≤ N, ∃ e ∈ adj j, (r j e).natAbs=minMargin j
  hold : ∀ j < N, 0 < minMargin j → adj (j+1)=adj j
  card_adj : ∀ j ≤ N, (adj j).card ≤ K-1

variable {E : Type*} [DecidableEq E] {K N : ℕ}

private lemma step_upper (tr : Trace E K N) {j : ℕ} (hj : j<N) (e : E) :
    tr.r (j+1) e ≤ tr.r j e+1 := by
  rw [tr.step j hj e]
  rcases tr.inc_mem j hj with h|h <;> rw [h] <;> split <;> omega

private def Mark (tr : Trace E K N) (e : E) (u : ℕ) : Prop :=
  u<N ∧ tr.query u=e ∧ tr.r u e=tr.r N e-1 ∧ ∀ j, u ≤ j → j ≤ N → 0 < tr.r j e

private lemma exists_mark (tr : Trace E K N) (e : E) (he : 2 ≤ tr.r N e) : ∃ u, Mark tr e u := by
  classical
  let Z := (Finset.range (N+1)).filter (fun j => tr.r j e ≤ 0)
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image Z id ⟨0,by simp [Z,tr.start]⟩
  have hzle : z ≤ N := by simpa [Z] using (Finset.mem_filter.mp hz).1
  have hzz := (Finset.mem_filter.mp hz).2
  have hzlt : z < N := by
    by_contra! h
    have hh : z=N := by omega
    rw [hh] at hzz
    omega
  have hzpos (j : ℕ) (hj : z<j) (hN : j≤N) : 0<tr.r j e := by
    by_contra! h
    exact (not_le_of_gt hj) (hmax j (by simp [Z,h]; omega))
  have hsu := step_upper tr hzlt e
  have h0 : tr.r (z+1) e ≤ 1 := by omega
  have hex : ∃ j, z<j ∧ j≤N ∧ tr.r N e ≤ tr.r j e := ⟨N,hzlt,le_rfl,le_rfl⟩
  let j := Nat.find hex
  obtain ⟨hj₁,hj₂,hj₃⟩ := Nat.find_spec hex
  have hj' : z+1 < j := by
    by_contra! h
    have heq : j=z+1 := by omega
    change tr.r N e ≤ tr.r j e at hj₃
    rw [heq] at hj₃
    omega
  let u := j-1
  have hjSucc : j=u+1 := by omega
  have hu₁ : z<u := by omega
  have hu₂ : u<N := by omega
  have hu₃ : tr.r u e < tr.r N e := by
    by_contra! h
    have hmin : j ≤ u := Nat.find_min' hex ⟨hu₁,hu₂.le,h⟩
    omega
  change tr.r N e ≤ tr.r j e at hj₃
  rw [hjSucc] at hj₃
  have heq : tr.r u e = tr.r N e-1 := by have h := step_upper tr hu₂ e; omega
  have hq : tr.query u=e := by
    by_contra h
    have hstep := tr.step u hu₂ e
    simp [h] at hstep
    omega
  exact ⟨u,hu₂,hq,heq,fun v hu hv => hzpos v (by omega) hv⟩

private lemma mark_min (tr : Trace E K N) {e : E} {u : ℕ} (h : Mark tr e u) :
    tr.minMargin u = (tr.r N e-1).toNat := by
  obtain ⟨hN,hq,hr,hp⟩ := h
  rw [tr.query_min u hN,hq,hr]
  have hh := hp u le_rfl hN.le
  omega

private lemma mark_mem (tr : Trace E K N) {e : E} {u : ℕ} (h : Mark tr e u) : e∈tr.adj u := by
  simpa [h.2.1] using tr.query_mem u h.1

private lemma exists_key (tr : Trace E K N) {u : ℕ} (hu : u<N) (hm : 0<tr.minMargin u) :
    ∃ v, u<v ∧ v≤N+1 ∧ (v≤N → tr.minMargin v=0) ∧
      (∀ j, u≤j → j<v → 0<tr.minMargin j) := by
  let ex : ∃ v, u<v ∧ (v=N+1 ∨ tr.minMargin v=0) := ⟨N+1,by omega,Or.inl rfl⟩
  let v := Nat.find ex
  obtain ⟨h₁,h₂⟩ := Nat.find_spec ex
  have hv : v≤N+1 := Nat.find_min' ex ⟨by omega,Or.inl rfl⟩
  refine ⟨v,h₁,hv,?_,?_⟩
  · intro h
    rcases h₂ with h₂|h₂
    · omega
    · exact h₂
  · intro j hj hlt
    rcases Nat.eq_or_lt_of_le hj with heq|hlt'
    · simpa [← heq] using hm
    · by_contra! h
      have hmin : v≤j := Nat.find_min' ex ⟨hlt',Or.inr (by omega)⟩
      omega

private lemma unchanged (tr : Trace E K N) {u v : ℕ} (huv : u≤v) (hv : v≤N)
    (hm : ∀ j, u≤j → j<v → 0<tr.minMargin j) : tr.adj u=tr.adj v := by
  induction v with
  | zero => rw [show u=0 by omega]
  | succ v ih =>
    by_cases h : u≤v
    · exact (ih h (by omega) (fun j h₁ h₂ => hm j h₁ (by omega))).trans
        (tr.hold v (by omega) (hm v h (by omega))).symm
    · rw [show u=v+1 by omega]

private lemma latest_zero (tr : Trace E K N) (w : E) (u : ℕ) :
    ∃ z, z≤u ∧ tr.r z w=0 ∧ ∀ j ≤ u, tr.r j w=0 → j≤z := by
  let S := (Finset.range (u+1)).filter (fun j => tr.r j w=0)
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S id ⟨0,by simp [S,tr.start]⟩
  have h := Finset.mem_filter.mp hz
  refine ⟨z,by simpa [S] using h.1,h.2,?_⟩
  intro j hj hj0
  exact hmax j (by simp [S,hj0]; omega)

variable [Fintype E] [Nonempty E]

/-- The deterministic excursion/mark bound. Interval times are state times; a
triple with endpoints `lo, hi` uses games `lo ≤ j < hi`. -/
theorem disjoint_excursions (tr : Trace E K N) (hK : 2 ≤ K)
    (hErr : ∃ e∈tr.adj N, tr.r N e ≤ 0) :
    ∃ (B : Finset ℕ) (w : ℕ → E) (lo hi : ℕ → ℕ),
      B.card ≤ Fintype.card E ∧
      (∀ v∈B, lo v < hi v ∧ hi v ≤ N) ∧
      (∀ v∈B, ∀ v'∈B, v<v' → w v=w v' → hi v ≤ lo v') ∧
      (∑ e, tr.r N e) + (↑(K-2:ℕ):ℤ)*(∑ v∈B, (tr.r (hi v) (w v) - tr.r (lo v) (w v))) ≤
        (↑(Fintype.card E-1:ℕ):ℤ) := by
  classical
  let T := Finset.univ.filter (fun e => 2 ≤ tr.r N e)
  let U (e : E) := if h : 2 ≤ tr.r N e then Classical.choose (exists_mark tr e h) else 0
  have hMark (e : E) (he : e∈T) : Mark tr e (U e) := by
    have h := (Finset.mem_filter.mp he).2
    simpa [U,h] using Classical.choose_spec (exists_mark tr e h)
  have hpos (e : E) (he : e∈T) : 0<tr.minMargin (U e) := by
    have ht := (Finset.mem_filter.mp he).2
    rw [mark_min tr (hMark e he)]
    omega
  let key (e : E) := if h : e∈T then Classical.choose (exists_key tr (hMark e h).1 (hpos e h)) else 0
  have hkey (e : E) (he : e∈T) : U e < key e ∧ key e≤N+1 ∧ (key e≤N → tr.minMargin (key e)=0) ∧
      (∀ j, U e≤j → j<key e → 0<tr.minMargin j) := by
    simpa only [key,dite_eq_left he] using Classical.choose_spec (exists_key tr (hMark e he).1 (hpos e he))
  let B := T.image key
  let G (v : ℕ) := T.filter (fun e => key e=v)
  have hG (v : ℕ) (hv : v∈B) : (G v).Nonempty := by
    obtain ⟨e,he,hh⟩ := Finset.mem_image.mp hv
    exact ⟨e,Finset.mem_filter.mpr ⟨he,hh⟩⟩
  let H (v : ℕ) := if h : v∈B then Classical.choose (Finset.exists_max_image (G v) (tr.r N) (hG v h)) else Classical.choice ‹Nonempty E›
  have hH (v : ℕ) (hv : v∈B) : H v∈G v ∧ ∀ e∈G v, tr.r N e≤tr.r N (H v) := by
    simpa only [H,dite_eq_left hv] using Classical.choose_spec (Finset.exists_max_image (G v) (tr.r N) (hG v hv))
  let height (v : ℕ) := tr.r N (H v)-1
  let u (v : ℕ) := U (H v)
  have hkv (v : ℕ) (hv : v∈B) : u v<v ∧ v≤N+1 ∧ (v≤N → tr.minMargin v=0) ∧
      (∀ j, u v≤j → j<v → 0<tr.minMargin j) := by
    have hh := Finset.mem_filter.mp (hH v hv).1
    simpa [u,hh.2] using hkey (H v) hh.1
  have sep (v : ℕ) (hv : v∈B) (v' : ℕ) (hv' : v'∈B) (h : v<v') : v≤u v' := by
    obtain ⟨_,hN,hz,_⟩ := hkv v hv
    obtain ⟨_,hN',_,hpos'⟩ := hkv v' hv'
    by_contra! hu
    have hy := hz (by omega)
    have hx := hpos' v hu.le h
    omega
  have hw (v : ℕ) (hv : v∈B) : ∃ w : E, ∃ lo hi : ℕ,
      lo<hi ∧ hi≤ min v N ∧ (v≤N → tr.r v w=0) ∧
      (∀ j≤u v, tr.r j w=0 → j≤lo) ∧
      tr.r hi w-tr.r lo w ≤ -height v ∧ (G v).card ≤ K-2 := by
    obtain ⟨hUv,hvN,hz,hm⟩ := hkv v hv
    let vx := min v N
    have hvx : vx≤N := min_le_right _ _
    have hh := (Finset.mem_filter.mp (hH v hv).1).1
    have huN : u v < N := (hMark (H v) hh).1
    have hAdj : tr.adj (u v)=tr.adj vx := unchanged tr (by dsimp [vx]; omega) hvx
      (fun j h₁ h₂ => hm j h₁ (lt_of_lt_of_le h₂ (min_le_left _ _)))
    have hGroup (e : E) (he : e∈G v) : e∈tr.adj vx := by
      obtain ⟨heT,heV⟩ := Finset.mem_filter.mp he
      obtain ⟨hUv',_,_,hm'⟩ := hkey e heT
      rw [heV] at hUv' hm'
      have hN := (hMark e heT).1
      have hAdj' : tr.adj (U e)=tr.adj vx := unchanged tr (by dsimp [vx]; omega) hvx
        (fun j h₁ h₂ => hm' j h₁ (lt_of_lt_of_le h₂ (min_le_left _ _)))
      exact hAdj' ▸ mark_mem tr (hMark e heT)
    have hW : ∃ w∈tr.adj vx, tr.r vx w ≤ 0 ∧ (v≤N → tr.r v w=0) := by
      by_cases h : v≤N
      · obtain ⟨w,hw,hmw⟩ := tr.min_attain v h
        have hw0 : tr.r v w=0 := by have hz' := hz h; omega
        exact ⟨w,by simpa [vx,min_eq_left h] using hw,by simp [vx,min_eq_left h,hw0],fun _ => hw0⟩
      · obtain ⟨w,hw,hw₀⟩ := hErr
        have hv' : N≤v := by omega
        exact ⟨w,by simpa [vx,min_eq_right hv'] using hw,by simpa [vx,min_eq_right hv'] using hw₀,by omega⟩
    obtain ⟨w,hw,hW0,hWz⟩ := hW
    have hWout : w∉G v := by
      intro h
      obtain ⟨ht,hkey'⟩ := Finset.mem_filter.mp h
      have hN := (hMark w ht).1
      have hUv' := (hkey w ht).1
      rw [hkey'] at hUv'
      exact (not_lt_of_ge hW0) ((hMark w ht).2.2.2 vx (by dsimp [vx]; omega) hvx)
    have hcard : (G v).card ≤ K-2 := by
      have hc := Finset.card_le_card (show G v ⊆ (tr.adj vx).erase w from fun e he =>
        Finset.mem_erase.mpr ⟨fun hh => hWout (hh ▸ he),hGroup e he⟩)
      rw [Finset.card_erase_of_mem hw] at hc
      have hh := tr.card_adj vx hvx
      omega
    have hAbs := tr.min_le (u v) huN.le w (by rwa [hAdj])
    have hheight : 1 ≤ height v := by
      have hm' := (Finset.mem_filter.mp hh).2
      dsimp [height]; omega
    have hAbs' : height v ≤ ((tr.r (u v) w).natAbs:ℤ) := by
      rw [mark_min tr (hMark (H v) hh)] at hAbs
      change (height v).toNat ≤ _ at hAbs
      omega
    by_cases hSign : 0 ≤ tr.r (u v) w
    · have hvx' : u v < vx := by dsimp [vx]; omega
      refine ⟨w,u v,vx,hvx',le_rfl,hWz,fun j hj _ => hj,?_,hcard⟩
      omega
    · obtain ⟨z,hzu,hz₀,hmax⟩ := latest_zero tr w (u v)
      have hzt : z<u v := by
        by_contra! h; have heq : z=u v := by omega
        rw [heq] at hz₀; omega
      refine ⟨w,z,u v,hzt,by omega,hWz,hmax,?_,hcard⟩
      omega
  let W (v : ℕ) := if h : v∈B then Classical.choose (hw v h) else Classical.choice ‹Nonempty E›
  have hw' (v : ℕ) (hv : v∈B) : ∃ lo hi : ℕ,
      lo<hi ∧ hi≤ min v N ∧ (v≤N → tr.r v (W v)=0) ∧
      (∀ j≤u v, tr.r j (W v)=0 → j≤lo) ∧
      tr.r hi (W v)-tr.r lo (W v) ≤ -height v ∧ (G v).card ≤ K-2 := by
    simpa only [W,dite_eq_left hv] using Classical.choose_spec (hw v hv)
  let lo (v : ℕ) := if h : v∈B then Classical.choose (hw' v h) else 0
  have hw'' (v : ℕ) (hv : v∈B) : ∃ hi : ℕ,
      lo v<hi ∧ hi≤ min v N ∧ (v≤N → tr.r v (W v)=0) ∧
      (∀ j≤u v, tr.r j (W v)=0 → j≤lo v) ∧
      tr.r hi (W v)-tr.r (lo v) (W v) ≤ -height v ∧ (G v).card ≤ K-2 := by
    simpa only [lo,dite_eq_left hv] using Classical.choose_spec (hw' v hv)
  let hi (v : ℕ) := if h : v∈B then Classical.choose (hw'' v h) else 0
  have good (v : ℕ) (hv : v∈B) : lo v<hi v ∧ hi v≤ min v N ∧ (v≤N → tr.r v (W v)=0) ∧
      (∀ j≤u v, tr.r j (W v)=0 → j≤lo v) ∧
      tr.r (hi v) (W v)-tr.r (lo v) (W v) ≤ -height v ∧ (G v).card ≤ K-2 := by
    simpa only [hi,dite_eq_left hv] using Classical.choose_spec (hw'' v hv)
  refine ⟨B,W,lo,hi,Finset.card_image_le.trans (Finset.card_le_univ _),?_,?_,?_⟩
  · intro v hv
    exact ⟨(good v hv).1,(good v hv).2.1.trans (min_le_right _ _)⟩
  · intro v hv v' hv' hlt hW
    have hN : v≤N := by have h := (hkv v' hv').2.1; omega
    have hz := (good v hv).2.2.1 hN
    rw [hW] at hz
    exact ((good v hv).2.1.trans (min_le_left _ _)).trans ((good v' hv').2.2.2.1 _ (sep v hv v' hv' hlt) hz)
  · let P := Finset.univ.filter (fun e => 0<tr.r N e)
    obtain ⟨w,hw,hw₀⟩ := hErr
    have hP : P.card ≤ Fintype.card E-1 := by
      have hc := Finset.card_le_card (show P ⊆ Finset.univ.erase w from fun e he =>
        Finset.mem_erase.mpr ⟨fun hh => (not_lt_of_ge hw₀) (hh ▸ (Finset.mem_filter.mp he).2), Finset.mem_univ _⟩)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ w)] using hc
    have hSigned : (∑ e, tr.r N e) ≤ (P.card:ℤ) + ∑ e∈T, (tr.r N e-1) := by
      have he (e : E) : tr.r N e ≤ (if 0<tr.r N e then 1 else 0) + (if 2≤tr.r N e then tr.r N e-1 else 0) := by
        split_ifs <;> omega
      have hh := Finset.sum_le_sum (fun e (_ : e∈Finset.univ) => he e)
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hh
      simpa [P,T] using hh
    have hGroup : (∑ e∈T, (tr.r N e-1)) ≤ (↑(K-2:ℕ):ℤ) * ∑ v∈B, height v := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ v∈B, ∑ e∈G v, (tr.r N e-1) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image.mpr ⟨e,he,rfl⟩) _
        _ ≤ _ := Finset.sum_le_sum (fun v hv => by
          have hH₀ : 0≤height v := by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (hH v hv).1).1).2
            dsimp [height]; omega
          calc
            _ ≤ ∑ _e∈G v, height v := Finset.sum_le_sum (fun e he => by have h := (hH v hv).2 e he; dsimp [height]; omega)
            _ ≤ _ := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (good v hv).2.2.2.2.2) hH₀)
    have hDrop := Finset.sum_le_sum (fun v hv => (good v hv).2.2.2.2.1)
    rw [Finset.sum_neg_distrib] at hDrop
    have hDrop' := mul_le_mul_of_nonneg_left hDrop (show (0:ℤ) ≤ (↑(K-2:ℕ):ℤ) by positivity)
    have hPN : (P.card:ℤ) ≤ (↑(Fintype.card E-1:ℕ):ℤ) := by exact_mod_cast hP
    linarith only [hSigned,hGroup,hDrop',hPN]

end LE.Ranking
