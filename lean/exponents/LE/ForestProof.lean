module

public import LE.Forest

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE.Forest
variable {K : ℕ}

private def edgeValue (s : State K) (u v : Fin K) : ℤ :=
  (s.edge v).elim 0 (fun em => if em.1=u then (em.2:ℤ) else 0)

private def net (s : State K) (e : Pair K) : ℤ :=
  edgeValue s e.val.1 e.val.2 - edgeValue s e.val.2 e.val.1

private def signInt (o : Bool) : ℤ := if o then 1 else -1

private lemma mkPair_comm (u v : Fin K) (h : u ≠ v) : mkPair u v h = mkPair v u h.symm := by
  rcases lt_or_gt_of_ne h with h₁|h₁
  · simp [mkPair, h₁, not_lt_of_gt h₁]
  · simp [mkPair, h₁, not_lt_of_gt h₁]

private lemma link_value (s : State K) (u v : Fin K) (h : u ≠ v)
    (hu : s.edge u = none) (hv : s.edge v = none) (x y : Fin K) :
    edgeValue (link s u v h hu) x y = edgeValue s x y + (if x=u ∧ y=v then 1 else 0) := by
  by_cases hy : y=v
  · subst y; by_cases hx : x=u <;> simp [edgeValue, link, hv, hx, eq_comm]
  · simp [edgeValue, link, hy]

private lemma replay_value (s : State K) (v u : Fin K) (m : ℕ) (h : s.edge v=some (u,m))
    (o : Bool) (x y : Fin K) :
    edgeValue (replayEdge s v u m h o) x y = edgeValue s x y +
      (if x=u ∧ y=v then signInt o else 0) := by
  by_cases hy : y=v
  · subst y
    have hm := (s.valid h).2
    by_cases hx : x=u
    · subst x
      cases o
      · by_cases h1 : m=1
        · simp [edgeValue, replayEdge, h, signInt, h1]
        · simp [edgeValue, replayEdge, h, signInt, h1]
          omega
      · simp [edgeValue, replayEdge, h, signInt]
    · cases o <;> by_cases h1 : m=1 <;> simp [edgeValue, replayEdge, h, h1, hx, eq_comm]
  · simp [edgeValue, replayEdge, hy]

private lemma ordered_pair_tests (e : Pair K) (u v : Fin K) (h : u ≠ v) (d : ℤ) :
    (if e.val.1=u ∧ e.val.2=v then d else 0) - (if e.val.2=u ∧ e.val.1=v then d else 0) =
      if e=mkPair u v h then (if u<v then d else -d) else 0 := by
  have he := e.prop
  rcases lt_or_gt_of_ne h with hl|hl
  · have hn : ¬(e.val.2=u ∧ e.val.1=v) := by rintro ⟨h₂,h₁⟩; rw [h₂,h₁] at he; exact (not_lt_of_gt hl) he
    simp [mkPair, hl, hn, Subtype.ext_iff, Prod.ext_iff]
  · have hn : ¬(e.val.1=u ∧ e.val.2=v) := by rintro ⟨h₁,h₂⟩; rw [h₁,h₂] at he; exact (not_lt_of_gt hl) he
    simp only [mkPair, dite_eq_right (not_lt_of_gt hl), ite_eq_right (not_lt_of_gt hl),
      ite_eq_right hn, zero_sub, Subtype.ext_iff, Prod.ext_iff]
    by_cases hh : e.val.2 = u ∧ e.val.1 = v
    · simp [hh]
    · have hh' : ¬(e.val.1 = v ∧ e.val.2 = u) := fun h => hh h.symm
      simp [hh, hh']

private lemma link_net (s : State K) (u v : Fin K) (h : u ≠ v)
    (hu : s.edge u = none) (hv : s.edge v = none) (e : Pair K) :
    net (link s u v h hu) e = net s e + (if e=mkPair u v h then (if u<v then 1 else -1) else 0) := by
  unfold net
  rw [link_value s u v h hu hv, link_value s u v h hu hv, ← ordered_pair_tests]
  ring

private lemma replay_net (s : State K) (v u : Fin K) (m : ℕ) (h : s.edge v=some (u,m))
    (hne : u ≠ v) (o : Bool) (e : Pair K) :
    net (replayEdge s v u m h o) e = net s e +
      (if e=mkPair u v hne then (if u<v then signInt o else -signInt o) else 0) := by
  unfold net
  rw [replay_value, replay_value, ← ordered_pair_tests]
  ring

private lemma next_net {s : State K} (mv : Move s) (o : Bool) (e : Pair K) :
    net (mv.next o) e = net s e + (if e=mv.query then signInt o else 0) := by
  cases mv with
  | merge u v h hu hv =>
      simp only [Move.next, Move.query]
      by_cases ho : uWins u v o = true
      · rw [ite_eq_left ho, link_net s u v h hu hv]
        rcases lt_or_gt_of_ne h with hh|hh <;> cases o <;> simp [uWins, hh, not_lt_of_gt hh, signInt] at ho ⊢
      · rw [ite_eq_right ho, link_net s v u h.symm hv hu, mkPair_comm v u h.symm]
        rcases lt_or_gt_of_ne h with hh|hh <;> cases o <;> simp [uWins, hh, not_lt_of_gt hh, signInt] at ho ⊢
  | play u v m h hun hmin =>
      have hne : u ≠ v := ne_of_apply_ne s.depth (s.valid h).1.ne
      simp only [Move.next, Move.query]
      rw [replay_net s v u m h hne]
      rcases lt_or_gt_of_ne hne with hh|hh <;> cases o <;> simp [uWins, hh, not_lt_of_gt hh, signInt]

private def truthNet (s : State K) (σ : Order K) (e : Pair K) : ℝ :=
  if honest σ e then (net s e:ℝ) else -(net s e:ℝ)

private lemma next_truthNet {s : State K} (mv : Move s) (o : Bool) (σ : Order K) (e : Pair K) :
    truthNet (mv.next o) σ e = truthNet s σ e + (if e=mv.query then sign (honest σ e) o else 0) := by
  unfold truthNet
  rw [next_net]
  by_cases h : e=mv.query
  · simp only [h, ite_true, Int.cast_add]
    cases honest σ mv.query <;> cases o <;> simp [signInt, sign] <;> ring
  · simp [h]

private def stateAt (hK : 2 ≤ K) : {n : ℕ} → State K → Path n → Fin (n+1) → State K
  | 0, s, _, _ => s
  | _n+1, s, z, j => Fin.cases s (fun i => stateAt hK ((move hK s).next (z 0)) (Fin.tail z) i) j

private lemma guess_eq_root {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) :
    (strategy hK n s).guess z = root (by omega) (stateAt hK s z (Fin.last n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [show Fin.last (n+1) = (Fin.last n).succ by rfl]
      cases hz : z 0 <;> simp only [strategy, Tree.guess, stateAt, hz, Bool.false_eq_true, ↓reduceIte,
        Fin.cases_succ, ih]

private lemma truthNet_stateAt {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n)
    (σ : Order K) (j : Fin (n+1)) (e : Pair K) :
    truthNet (stateAt hK s z j) σ e = truthNet s σ e + recordAt (strategy hK n s) σ z j.val e := by
  classical
  induction n generalizing s with
  | zero => simp [stateAt, recordAt]
  | succ n ih =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [stateAt, recordAt]
      · rw [recordAt, Fin.sum_univ_succ]
        simp only [stateAt, Fin.cases_succ, ih, next_truthNet, strategy, Tree.play, Fin.cases_zero,
          Fin.cases_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, true_and, Nat.succ_lt_succ_iff]
        rw [recordAt]
        by_cases hE : e = (move hK s).query
        · cases z 0 <;> simp [hE, Fin.tail, add_assoc]
        · have hE' : (move hK s).query ≠ e := Ne.symm hE
          cases z 0 <;> simp [hE, hE', Fin.tail]

private def moveMargin {s : State K} : Move s → ℕ
  | .merge .. => 0
  | .play _ _ m .. => m

private def Bounded (M : ℕ) (s : State K) : Prop :=
  ∀ {x y m}, s.edge x = some (y,m) → m ≤ M+1

private lemma next_bounded (M : ℕ) {s : State K} (mv : Move s) (o : Bool)
    (hb : Bounded M s) (hm : moveMargin mv ≤ M) : Bounded M (mv.next o) := by
  cases mv with
  | merge u v h hu hv =>
      have hLink (x y : Fin K) (hxy : x ≠ y) (hx : s.edge x = none) : Bounded M (link s x y hxy hx) := by
        intro v' u' m' he
        by_cases hy : v'=y
        · simp [link, hy] at he; omega
        · exact hb (by simpa [link, hy] using he)
      simp only [Move.next]
      split
      · intro x y m he; exact hLink u v h hu he
      · intro x y m he; exact hLink v u h.symm hv he
  | play u v m h hun hmin =>
      intro x y w hw
      by_cases hx : x=v
      · subst x
        have hm' : m ≤ M := hm
        simp only [Move.next, replayEdge, ite_true] at hw
        split_ifs at hw <;> simp_all <;> omega
      · exact hb (by simpa [Move.next, replayEdge, hx] using hw)

private lemma stateAt_bounded {n : ℕ} (hK : 2 ≤ K) (s : State K) (z : Path n) (M : ℕ)
    (hb : Bounded M s) (hm : ∀ j, moveMargin (move hK (stateAt hK s z j)) ≤ M) :
    ∀ j, Bounded M (stateAt hK s z j) := by
  induction n generalizing s with
  | zero => intro j; exact hb
  | succ n ih =>
      intro j
      refine Fin.cases hb (fun i => ?_) j
      have h0 := hm 0
      exact ih ((move hK s).next (z 0)) (Fin.tail z) (next_bounded M _ _ hb h0) (fun u => hm u.succ) i

private lemma edge_neq {s : State K} {u v : Fin K} {m : ℕ} (h : s.edge v = some (u,m)) : u ≠ v :=
  ne_of_apply_ne s.depth (s.valid h).1.ne

private lemma zero_value_of_missing (s : State K) (u v : Fin K)
    (h : ∀ m, s.edge v ≠ some (u,m)) : edgeValue s u v = 0 := by
  unfold edgeValue
  cases he : s.edge v with
  | none => rfl
  | some em =>
      obtain ⟨w,m⟩ := em
      by_cases heq : w=u
      · subst w; exact False.elim (h m he)
      · simp [heq]

private lemma opposite_zero {s : State K} {u v : Fin K} {m : ℕ} (h : s.edge v = some (u,m)) :
    edgeValue s v u = 0 := by
  apply zero_value_of_missing
  intro m' ho
  exact (s.valid h).1.asymm (s.valid ho).1

private lemma truthNet_edge {s : State K} {u v : Fin K} {m : ℕ} (h : s.edge v = some (u,m))
    (σ : Order K) : truthNet s σ (mkPair u v (edge_neq h)) = if σ u < σ v then (m:ℝ) else -(m:ℝ) := by
  have h1 : edgeValue s u v = (m:ℤ) := by simp [edgeValue, h]
  have h2 := opposite_zero h
  have hne := edge_neq h
  have hs := σ.injective.ne hne
  rcases lt_or_gt_of_ne hne with hlt|hlt <;> rcases lt_or_gt_of_ne hs with hs'|hs' <;>
    simp [truthNet, mkPair, hlt, hs', not_lt_of_gt hlt, not_lt_of_gt hs', honest, net, h1, h2]

private lemma edge_from_nonzero (s : State K) (σ : Order K) (e : Pair K) (hn : truthNet s σ e ≠ 0) :
    ∃ (u v : Fin K) (m : ℕ) (he : s.edge v = some (u,m)), e = mkPair u v (edge_neq he) := by
  by_cases h₁ : ∃ m, s.edge e.val.2 = some (e.val.1,m)
  · obtain ⟨m,hm⟩ := h₁
    exact ⟨e.val.1,e.val.2,m,hm,by simp [mkPair, e.prop]⟩
  by_cases h₂ : ∃ m, s.edge e.val.1 = some (e.val.2,m)
  · obtain ⟨m,hm⟩ := h₂
    exact ⟨e.val.2,e.val.1,m,hm,by simp [mkPair, not_lt_of_gt e.prop]⟩
  push Not at h₁ h₂
  exact False.elim (hn (by simp [truthNet, net, zero_value_of_missing _ _ _ h₁, zero_value_of_missing _ _ _ h₂]))

private lemma truthNet_bounded (s : State K) (M : ℕ) (hb : Bounded M s) (σ : Order K) (e : Pair K) :
    truthNet s σ e ≤ (M:ℝ)+1 := by
  by_cases h : truthNet s σ e = 0
  · rw [h]; positivity
  · obtain ⟨u,v,m,he,rfl⟩ := edge_from_nonzero s σ e h
    rw [truthNet_edge he]
    split
    · exact_mod_cast hb he
    · linarith only [show (0:ℝ) ≤ m by positivity, show (0:ℝ) ≤ M by positivity]

private lemma first_rank_zero (hK : 0 < K) (σ : Order K) : (σ (first hK σ)).val = 0 := by
  simp [first]

private lemma root_is_root' (hK : 0 < K) (s : State K) : s.edge (root hK s) = none :=
  Classical.choose_spec (exists_root hK s)

private lemma final_positive_card (hK : 2 ≤ K) (s : State K) (σ : Order K)
    (hbad : root (by omega) s ≠ first (by omega) σ) :
    (Finset.univ.filter (fun e => 0 < truthNet s σ e)).card ≤ K-2 := by
  classical
  let R := root (by omega) s
  let T := first (by omega) σ
  let S := Finset.univ.filter (fun e => 0 < truthNet s σ e)
  let V := (Finset.univ.erase R).erase T
  have hex (e : Pair K) (hpos : 0 < truthNet s σ e) :
      ∃ (v u : Fin K) (m : ℕ) (he : s.edge v = some (u,m)), σ u < σ v ∧ e = mkPair u v (edge_neq he) := by
    obtain ⟨u,v,m,he,hEq⟩ := edge_from_nonzero s σ e hpos.ne'
    refine ⟨v,u,m,he,?_,hEq⟩
    rw [hEq,truthNet_edge he] at hpos
    split at hpos
    · assumption
    · exfalso; linarith only [hpos, show (0:ℝ) ≤ m by positivity]
  let f (e : Pair K) : Fin K := if h : 0 < truthNet s σ e then Classical.choose (hex e h) else R
  have hf (e : Pair K) (he : e ∈ S) : ∃ (u : Fin K) (m : ℕ) (h : s.edge (f e) = some (u,m)),
      σ u < σ (f e) ∧ e = mkPair u (f e) (edge_neq h) := by
    have hpos : 0 < truthNet s σ e := (Finset.mem_filter.mp he).2
    simpa only [f, dite_eq_left hpos] using Classical.choose_spec (hex e hpos)
  have hmap : Set.MapsTo f (S:Set (Pair K)) (V:Set (Fin K)) := by
    intro e he
    obtain ⟨u,m,h,ht,_⟩ := hf e he
    have hR : f e ≠ R := by
      intro heq
      rw [heq, root_is_root'] at h
      contradiction
    have hT : f e ≠ T := by
      intro heq
      rw [heq, Fin.lt_def, first_rank_zero] at ht
      exact Nat.not_lt_zero _ ht
    simp [V, hR,hT]
  have hinj : (S:Set (Pair K)).InjOn f := by
    intro e he e' he' hEq
    obtain ⟨u,m,h,_,heq⟩ := hf e he
    obtain ⟨u',m',h',_,heq'⟩ := hf e' he'
    have hc : s.edge (f e) = some (u',m') := hEq.symm ▸ h'
    have hm : (u,m) = (u',m') := Option.some.inj (h.symm.trans hc)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
    rw [heq,heq']
    simp [mkPair,hEq]
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  have hT : T ∈ Finset.univ.erase R := by simp [T,R,hbad.symm]
  simpa [V, S, Finset.card_erase_of_mem hT, Finset.card_erase_of_mem (Finset.mem_univ R),
    Fintype.card_fin, Nat.sub_sub] using hc

private lemma unordered_eq {a b c d : Fin K} {hab : a ≠ b} {hcd : c ≠ d}
    (h : mkPair a b hab = mkPair c d hcd) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases lt_or_gt_of_ne hab with h₁|h₁ <;> rcases lt_or_gt_of_ne hcd with h₂|h₂ <;>
    simp [mkPair,h₁,h₂,not_lt_of_gt h₁,not_lt_of_gt h₂,Subtype.ext_iff] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

private lemma witness_of_move (hK : 2 ≤ K) {s t : State K} (mv : Move s) (hm : 0 < moveMargin mv)
    (σ : Order K) (hc : (Finset.univ.filter (fun e => 0 < truthNet t σ e)).card ≤ K-2) :
    ∃ e, truthNet t σ e ≤ 0 ∧ (moveMargin mv:ℝ) ≤ |truthNet s σ e| := by
  classical
  cases mv with
  | merge u v h hu hv => simp [moveMargin] at hm
  | play u v m h hun hmin =>
      let R := root (by omega) s
      let V := Finset.univ.erase R
      let P := Finset.univ.filter (fun e => 0 < truthNet t σ e)
      have hasEdge (x : Fin K) (hx : x ∈ V) : ∃ (y : Fin K) (z : ℕ), s.edge x = some (y,z) := by
        cases he : s.edge x with
        | none =>
            have heq : x=R := hun x R he (root_is_root' _ s)
            exact False.elim ((Finset.ne_of_mem_erase hx) heq)
        | some em => exact ⟨em.1,em.2,by cases em; rfl⟩
      have hasPair (x : Fin K) (hx : x ∈ V) :
          ∃ (e : Pair K) (y : Fin K) (z : ℕ) (he : s.edge x = some (y,z)), e = mkPair y x (edge_neq he) := by
        obtain ⟨y,z,he⟩ := hasEdge x hx
        exact ⟨_,y,z,he,rfl⟩
      let f (x : Fin K) : Pair K := if hx : x ∈ V then Classical.choose (hasPair x hx) else mkPair u v (edge_neq h)
      have hPair (x : Fin K) (hx : x ∈ V) :
          ∃ (y : Fin K) (z : ℕ) (he : s.edge x = some (y,z)), f x = mkPair y x (edge_neq he) := by
        simpa only [f,dite_eq_left hx] using Classical.choose_spec (hasPair x hx)
      have hInj : (V:Set (Fin K)).InjOn f := by
        intro x hx y hy hEq
        obtain ⟨x',mx,hx',heqx⟩ := hPair x hx
        obtain ⟨y',my,hy',heqy⟩ := hPair y hy
        rw [heqx, heqy] at hEq
        rcases unordered_eq hEq with ⟨_,heq⟩|⟨rfl,rfl⟩
        · exact heq
        · exact False.elim ((s.valid hx').1.asymm (s.valid hy').1)
      by_contra! hnone
      have hMaps : Set.MapsTo f (V:Set (Fin K)) (P:Set (Pair K)) := by
        intro x hx
        obtain ⟨y,w,he,heq⟩ := hPair x hx
        have hlarge : (m:ℝ) ≤ |truthNet s σ (f x)| := by
          rw [heq,truthNet_edge he]
          have hcast : (m:ℝ) ≤ w := by exact_mod_cast hmin he
          split <;> simpa [abs_of_nonneg (show 0 ≤ (w:ℝ) by positivity)] using hcast
        by_contra hMissing
        have hnonpos : truthNet t σ (f x) ≤ 0 := by simpa [P, not_lt] using hMissing
        exact (not_lt_of_ge (by simpa [moveMargin] using hlarge)) (hnone (f x) hnonpos)
      have hlt := (Finset.card_le_card_of_injOn f hMaps hInj).trans hc
      have he : V.card = K-1 := by simp [V,Finset.card_erase_of_mem (Finset.mem_univ R)]
      omega

private lemma init_truthNet (σ : Order K) (e : Pair K) : truthNet (init K) σ e = 0 := by
  simp [truthNet, net, edgeValue, init]

private lemma forest_trace_cover {N : ℕ} (hK : 2 ≤ K) (σ : Order K) (z : Path N)
    (hbad : (strategy hK N (init K)).guess z ≠ first (by omega) σ) :
    let t := strategy hK N (init K)
    ∃ (u : Fin (N+1)) (M : ℝ),
      0 ≤ M ∧ (∀ e, recordAt t σ z N e ≤ M+1) ∧
      (Finset.univ.filter (fun e => 0 < recordAt t σ z N e)).card ≤ K-2 ∧
      (M = 0 ∨ ∃ e, recordAt t σ z N e ≤ 0 ∧ M ≤ |recordAt t σ z u.val e|) := by
  classical
  let t := strategy hK N (init K)
  let st := stateAt hK (init K) z
  let mg (j : Fin (N+1)) := moveMargin (move hK (st j))
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N+1))) mg (by simp)
  let M := mg u
  have hm : ∀ j, moveMargin (move hK (st j)) ≤ M := fun j => hu j (Finset.mem_univ j)
  have hbound : Bounded M (st (Fin.last N)) :=
    stateAt_bounded hK (init K) z M (by simp [Bounded,init]) hm (Fin.last N)
  have hRecord (j : Fin (N+1)) (e : Pair K) : truthNet (st j) σ e = recordAt t σ z j.val e := by
    simp [st,t,truthNet_stateAt,init_truthNet]
  have hbad' : root (by omega) (st (Fin.last N)) ≠ first (by omega) σ := by
    rwa [guess_eq_root] at hbad
  have hc := final_positive_card hK (st (Fin.last N)) σ hbad'
  simp only [hRecord, Fin.val_last] at hc
  refine ⟨u,(M:ℝ),by positivity,?_,hc,?_⟩
  · intro e
    have hh := truthNet_bounded (st (Fin.last N)) M hbound σ e
    simpa [hRecord] using hh
  · by_cases hM : M=0
    · exact Or.inl (by exact_mod_cast hM)
    · have hmpos : 0 < moveMargin (move hK (st u)) := Nat.pos_of_ne_zero hM
      have hc' := final_positive_card hK (st (Fin.last N)) σ hbad'
      have hw := witness_of_move hK (move hK (st u)) hmpos σ hc'
      exact Or.inr (by simpa [mg,M,hRecord] using hw)

/-- The directed-forest winner rule has the sharp finite exponent upper bound,
conditionally on each true order. -/
theorem winner_conditional_upper {N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (σ : Order K) :
    conditionalError p σ (strategy hK N (init K)) (first (by omega)) ≤
      ((N+1)*4^(Fintype.card (Pair K)) : ℕ) *
      Real.exp (logOdds p * (1/(K:ℝ)*(K-2 : ℕ))) *
      Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) :=
  conditionalError_le_of_forest_records hK hp hp' σ _ _ (fun z => forest_trace_cover hK σ z)

/-- The directed-forest winner rule, expressed in the shared model, has the
sharp finite Bayes error upper bound at every horizon. -/
theorem winner_error_upper {N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    1 - NoisyTournament.successW p (winner hK N) ≤
      ((N+1)*4^(Fintype.card (Pair K)) : ℕ) *
      Real.exp (logOdds p * (1/(K:ℝ)*(K-2 : ℕ))) *
      Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) := by
  rw [← winner_success_normalize (by omega), winner, normalize_toShared, ← error_eq_one_sub_success]
  unfold error
  let B : ℝ := ((N+1)*4^(Fintype.card (Pair K)) : ℕ) *
    Real.exp (logOdds p * (1/(K:ℝ)*(K-2 : ℕ))) * Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)))
  change (∑ s : Order K, _) / (K.factorial:ℝ) ≤ B
  apply (div_le_iff₀ (by positivity : (0:ℝ) < K.factorial)).mpr
  calc
    _ ≤ ∑ _s : Order K, B := Finset.sum_le_sum (fun σ _ => winner_conditional_upper hK hp hp' σ)
    _ = _ := by simp [Fintype.card_perm, mul_comm]

end LE.Forest
