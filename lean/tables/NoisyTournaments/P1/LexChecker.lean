import NoisyTournaments.P1.Lex
import NoisyTournaments.Fast
import NoisyKernelP1

/-!
# Agent P1: verified checker for the lexicographic two-ratio DP

Same architecture as LA's `Impl.checkTables_sound`: an untrusted builder fills one hash table per
number of remaining games; the checker re-verifies every entry against the DP recursion (children
looked up after a relabelling checked at run time to be a permutation) and the leaf evaluator.
-/

namespace NoisyTournament.ImplP1

open Finset NoisyTournament NoisyTournament.Impl NoisyTournament.P1

/-! ## Lexicographic max of pairs -/

lemma lexLt_iff (x y : ℕ × ℕ) : lexLt x y = true ↔ toLex x < toLex y := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp [lexLt]

lemma toLex_lmax (x y : ℕ × ℕ) : toLex (lmax x y) = max (toLex x) (toLex y) := by
  unfold lmax
  split_ifs with h
  · rw [lexLt_iff] at h; exact (max_eq_right h.le).symm
  · rw [lexLt_iff, not_lt] at h; exact (max_eq_left h).symm

lemma lmaxList_cons {β : Type} (x : β) (l : List β) (f : β → ℕ × ℕ) :
    lmaxList (x :: l) f = lmax (f x) (lmaxList l f) := rfl

lemma lmaxList_map {β γ : Type} (l : List β) (g : β → γ) (f : γ → ℕ × ℕ) :
    lmaxList (l.map g) f = lmaxList l (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, lmaxList_cons, ih, Function.comp_apply]

lemma lmaxList_eq_sup' {β : Type} [DecidableEq β] (f : β → ℕ × ℕ) :
    ∀ (l : List β) (hl : l.toFinset.Nonempty),
      toLex (lmaxList l f) = l.toFinset.sup' hl (fun x => toLex (f x)) := by
  intro l
  induction l with
  | nil => intro hl; simp at hl
  | cons x l ih =>
    intro hl
    rw [lmaxList_cons, toLex_lmax]
    by_cases hne : l.toFinset.Nonempty
    · simp only [List.toFinset_cons]
      rw [Finset.sup'_insert hne, ih hne]
    · have hl0 : l = [] := by simpa using hne
      subst hl0
      simp only [lmaxList, List.foldr_nil, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.sup'_singleton]
      exact max_eq_left (by rw [Prod.Lex.toLex_le_toLex]; omega)

lemma lmaxPairs_cons (K gA gB : ℕ) (canon : St → St) (x : Fin K × Fin K) (pl : List (Fin K × Fin K))
    (T : Std.HashMap St (ℕ × ℕ)) (a : St) :
    lmaxPairs K gA gB canon (x :: pl) T a
      = lmaxStep (lpairTerm K gA gB canon T a x) (lmaxPairs K gA gB canon pl T a) := rfl

lemma lmaxPairs_eq {K gA gB : ℕ} {canon : St → St} {T : Std.HashMap St (ℕ × ℕ)} {a : St}
    (g : Fin K × Fin K → ℕ × ℕ) :
    ∀ (pl : List (Fin K × Fin K)) (m : ℕ × ℕ),
      (∀ x ∈ pl, ∀ t, lpairTerm K gA gB canon T a x = some t → t = g x) →
      lmaxPairs K gA gB canon pl T a = some m → m = lmaxList pl g := by
  intro pl
  induction pl with
  | nil => intro m _ h; simp [lmaxPairs] at h; simp [lmaxList, h]
  | cons x pl ih =>
    intro m hg h
    rw [lmaxPairs_cons] at h
    cases ht : lpairTerm K gA gB canon T a x with
    | none => simp [ht, lmaxStep] at h
    | some t =>
      cases hm : lmaxPairs K gA gB canon pl T a with
      | none => simp [ht, hm, lmaxStep] at h
      | some m' =>
        simp only [ht, hm, lmaxStep, Option.some.injEq] at h
        have h1 : t = g x := hg x (by simp) t ht
        have h2 : m' = lmaxList pl g := ih m' (fun y hy => hg y (by simp [hy])) hm
        rw [lmaxList_cons, ← h, h1, h2]

/-! ## The recursion in list form -/

section Sound

variable {K : ℕ} (A B : ℕ × ℕ)

lemma lexDP_succ_eq_lmaxList (hK : 2 ≤ K) (r : ℕ) (d : Net K) :
    ofLex (lexDP A B (r + 1) d) = lmaxList (pairsLTList K) (fun x => ofLex (lexComb A B d x
      (lexDP A B r (addNet d x.1 x.2)) (lexDP A B r (addNet d x.2 x.1)))) := by
  have hne := pairs_nonempty hK
  have hne' : (pairsLT K).Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairsLT]⟩
  have hne'' : (pairsLTList K).toFinset.Nonempty := by rwa [toFinset_pairsLTList]
  simp only [lexDP, hne, dite_true]
  rw [sup'_pairs_eq_pairsLT _ (fun i j => ?_) hne hne']
  · apply toLex.injective
    rw [lmaxList_eq_sup' _ _ hne'']
    simp only [toLex_ofLex]
    congr 1
    exact (toFinset_pairsLTList K).symm
  · simp only [lexComb]
    congr 1
    exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem lcheckTables_sound (hK : 2 ≤ K) {base : ℕ} {baseVal : St → Option (ℕ × ℕ)}
    {canon : St → St} {T : LTables}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v →
      toLex v = lexDP A B base (toNet K a))
    (hT : lcheckTables K (A.1 * A.2) (B.1 * B.2) base baseVal canon (pairsLTList K) T = true) :
    ∀ r (hr : r < T.size) key v, (T[r])[key]? = some v → lexDP A B r (toNet K key) = toLex v := by
  simp only [lcheckTables, List.all_eq_true, List.mem_range, allPar_eq _ _ _ (by norm_num : 0 < 2048)] at hT
  have hentry : ∀ r (hr : r < T.size) key v, (T[r])[key]? = some v →
      lentryOK K (A.1 * A.2) (B.1 * B.2) base baseVal canon (pairsLTList K) T r key v = true := by
    intro r hr key v hkv
    have := hT r hr
    rw [Array.getElem?_eq_getElem hr, Option.getD_some] at this
    exact this (key, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hkv)
  intro r
  induction r with
  | zero =>
    intro hr key v hkv
    have h := hentry 0 hr key v hkv
    simp only [lentryOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hsz, h⟩ := h
    split_ifs at h with h0
    · subst h0; rw [hbase key hsz v (beq_iff_eq.1 h)]
    · omega
  | succ r ih =>
    intro hr key v hkv
    have h := hentry (r + 1) hr key v hkv
    simp only [lentryOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hsz, h⟩ := h
    split_ifs at h with h0 h1
    · rw [hbase key hsz v (beq_iff_eq.1 h), h0]
    · have hr' : r < T.size := by omega
      simp only [Nat.add_sub_cancel, Array.getElem?_eq_getElem hr'] at h
      have hm := beq_iff_eq.1 h
      apply ofLex.injective
      rw [lexDP_succ_eq_lmaxList A B hK, ofLex_toLex]
      refine (lmaxPairs_eq _ (pairsLTList K) v (fun x hx t ht => ?_) hm).symm
      have hx' : x.1 < x.2 := mem_pairsLTList.1 hx
      simp only [lpairTerm, Option.bind_eq_bind, Option.pure_def] at ht
      cases h1 : (T[r])[canon (addNetA K key x.1 x.2)]? with
      | none => simp [h1] at ht
      | some v1 =>
        cases h2 : (T[r])[canon (addNetA K key x.2 x.1)]? with
        | none => simp [h1, h2] at ht
        | some v2 =>
          simp only [h1, h2, Option.bind_some, Option.some.injEq] at ht
          have hs1 : (addNetA K key x.1 x.2).size = K * K := by rw [size_addNetA, hsz]
          have hs2 : (addNetA K key x.2 x.1).size = K * K := by rw [size_addNetA, hsz]
          obtain ⟨hc1, π1, hπ1⟩ := hcanon _ hs1
          obtain ⟨hc2, π2, hπ2⟩ := hcanon _ hs2
          have e1 := ih hr' _ _ h1
          have e2 := ih hr' _ _ h2
          rw [hπ1, lexDP_relabel, toNet_addNetA hsz (ne_of_lt hx')] at e1
          rw [hπ2, lexDP_relabel, toNet_addNetA hsz (ne_of_lt hx').symm] at e2
          rw [← ht, e1, e2]
          rfl

/-- Soundness of `lverify`: every listed `(r, state, value)` is an exact `lexDP` value. -/
theorem lverify_sound (hK : 2 ≤ K) {base : ℕ} {baseVal : St → Option (ℕ × ℕ)}
    {canon : St → St} {T : LTables} {vals : List (ℕ × St × (ℕ × ℕ))}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v →
      toLex v = lexDP A B base (toNet K a))
    (h : lverify K (A.1 * A.2) (B.1 * B.2) base baseVal canon T vals = true) :
    ∀ v ∈ vals, v.2.1.size = K * K → lexDP A B v.1 (toNet K v.2.1) = toLex v.2.2 := by
  simp only [lverify, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hT, hv⟩ := h
  intro v hmem hsz
  have h1 := hv v hmem
  have hlt : v.1 < T.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (by omega)] at h1
    simp at h1
  rw [Array.getElem?_eq_getElem hlt, Option.getD_some] at h1
  have := lcheckTables_sound A B hK hcanon hbase hT v.1 hlt _ _ h1
  obtain ⟨-, π, hπ⟩ := hcanon v.2.1 hsz
  rw [hπ, lexDP_relabel] at this
  exact this

end Sound

/-! ## Leaf evaluator -/

/-- Flat indices `i*K+j` of the pairs with `i` not above `j` in `σ`. -/
def notAboveList {K : ℕ} (σ : Equiv.Perm (Fin K)) : List ℕ :=
  (List.finRange K).flatMap (fun i => (List.finRange K).filterMap
    (fun j => if σ i < σ j then none else some (i.val * K + j.val)))

/-- Index-list table of all orders: (above, not above). -/
def lexTable (K : ℕ) : List (Array ℕ × Array ℕ) :=
  (permList K).map (fun σ => ((aboveList σ).toArray, (notAboveList σ).toArray))

lemma notAboveSum_eq {K : ℕ} {a : St} (ha : a.size = K * K) (σ : Equiv.Perm (Fin K)) :
    idxSum (notAboveList σ).toArray (a.map Int.toNat) = disagree σ (toNet K a) := by
  rw [idxSum, List.foldl_toArray, foldl_add_eq, zero_add, notAboveList, sum_map_flatMap, disagree,
    Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  rw [sum_map_filterMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left (fun j _ => ?_)
  simp only [Better]
  by_cases h : σ i < σ j
  · simp only [h, if_true]
  · simp only [h, if_false]; exact pos_get ha i j

lemma aboveSum_eq' {K : ℕ} {a : St} (ha : a.size = K * K) (σ : Equiv.Perm (Fin K)) :
    idxSum (aboveList σ).toArray (a.map Int.toNat) = agree σ (toNet K a) :=
  aboveSum_eq ha σ

lemma lleaf_spec {K : ℕ} (A B : ℕ × ℕ) : ∀ a : St, a.size = K * K → ∀ v,
    lleaf A.1 A.2 B.1 B.2 (lexTable K) a = some v → toLex v = lexDP A B 0 (toNet K a) := by
  intro a ha v h
  simp only [lleaf, Option.some.injEq] at h
  rw [← h, lexTable, lmaxList_map]
  have hne : (permList K).toFinset.Nonempty := by rw [toFinset_permList]; exact univ_nonempty
  rw [lmaxList_eq_sup' _ _ hne]
  simp only [lexDP, lexLeaf]
  rw [Finset.sup'_congr hne (toFinset_permList K) (fun σ _ => rfl)]
  refine Finset.sup'_congr _ rfl (fun σ _ => ?_)
  simp only [Function.comp_apply, aboveSum_eq' ha, notAboveSum_eq ha, wt]

end NoisyTournament.ImplP1
