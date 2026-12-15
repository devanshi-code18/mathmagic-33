module

public import G17M.Count

/-! Module copy (namespace `...G17`) of `MM33LB/GCert/Check.lean` for the sharded g(17) certificate. -/

/-!
# Certificate checkers for `g(K)` and their soundness

Certificates are T4's (`gsearch.cpp` / `verify.py` semantics):
* positive (`checkPos_sound`): a strategy DAG over posets; entry `i` claims
  `canReach (extA up_i) t_i`; its game `a` vs `b` has two children, each either verified by a count
  (`t = 2`: the child has at least 2 consistent orders) or equal, after an explicit relabelling, to
  the poset of an entry with claim `≥ t - 1`. Conclusion: `T ≤ g(K)`.
* negative (`checkNeg_sound`): entry `i` claims `¬ canReach (extA up_i) t_i`; `E` entries by a count
  (`#ext < 2^t`), `N` entries by one item for every incomparable pair: a count refutation
  (`min(#ext(P+a<b), #ext(P+b<a)) < 2^(t-1)`) or a child equal, after relabelling, to an entry with
  claim `≤ t - 1`. Comparable pairs and `a = b` are refuted by the semantics (one child empty).
  Conclusion: `g(K) < T`.
The parsers are untrusted: the soundness theorems hold for every array of entries.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

theorem extA_root {K : ℕ} {up : Array Nat} (h : rootOK K up = true) : extA K up = univ := by
  ext σ
  simp only [mem_univ, iff_true, mem_extA]
  intro i j hij
  simp only [rootOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  simp [relA, h i i.2] at hij

theorem canReach_of_two_le_count {K : ℕ} {up : Array Nat} (h : 2 ≤ countA K up) :
    canReach (extA K up) 1 :=
  canReach_one_of_two_le_card (by rw [← countA_eq_card]; exact h)


/-! ### Witness linear extensions -/

theorem nodupB_sound {K : ℕ} : ∀ {l : List (Fin K)}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
      simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hx : x ∉ l := by
        intro hx
        have := List.contains_iff_mem.2 hx
        rw [this] at h
        exact Bool.noConfusion h.1
      exact List.nodup_cons.2 ⟨hx, nodupB_sound h.2⟩

theorem goodB_sound {K : ℕ} (r : Fin K → Fin K → Bool) :
    ∀ {l : List (Fin K)}, goodB r l = true → Good r l
  | [], _ => by simp [Good]
  | x :: l, h => by
      simp only [goodB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hxx, hall⟩, hl⟩ := h
      have ih := goodB_sound r hl
      refine ⟨List.pairwise_cons.2 ⟨hall, ih.1⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hxx
      · exact ih.2 a ha

theorem validOrder_sound {K : ℕ} {up : Array Nat} {l : List (Fin K)}
    (h : validOrder K up l = true) : ∃ σ ∈ extA K up, toL σ = l := by
  simp only [validOrder, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hnd⟩, hgood⟩ := h
  have hnd' := nodupB_sound hnd
  have hall : ∀ x, x ∈ l := by
    have hcard : l.toFinset.card = (univ : Finset (Fin K)).card := by
      rw [List.toFinset_card_of_nodup hnd', hlen, card_univ, Fintype.card_fin]
    have := Finset.eq_univ_of_card _ (hcard.trans Finset.card_univ)
    intro x
    exact List.mem_toFinset.1 (this ▸ mem_univ x)
  obtain ⟨σ, hσ⟩ := exists_toL_eq hnd' hall
  refine ⟨σ, ?_, hσ⟩
  have hg := goodB_sound _ hgood
  rw [← hσ] at hg
  exact (good_toL_iff (relF K up) σ).1 hg

theorem nonemptyW_sound {K : ℕ} {up : Array Nat} (h : nonemptyW K up = true) :
    (extA K up).Nonempty := by
  obtain ⟨σ, hσ, _⟩ := validOrder_sound h
  exact ⟨σ, hσ⟩

theorem twoW_sound {K : ℕ} {up : Array Nat} (h : twoW K up = true) : 2 ≤ (extA K up).card := by
  simp only [twoW, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, hne⟩ := h
  obtain ⟨σ1, hσ1, e1⟩ := validOrder_sound h1
  obtain ⟨σ2, hσ2, e2⟩ := validOrder_sound h2
  apply Finset.one_lt_card.2
  refine ⟨σ1, hσ1, σ2, hσ2, fun h => hne ?_⟩
  rw [← e1, ← e2, h]

/-! ### Positive certificates -/

theorem all_getD {α : Type} [Inhabited α] {p : α → Bool} {cert : Array α} (h : cert.all p = true)
    {i : ℕ} (hi : i < cert.size) : p (cert.getD i default) = true := by
  rw [Array.all_eq_true] at h
  have := h i hi
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using this

theorem pChildOK_sound {K : ℕ} {cert : Array PEnt} {t : ℕ} {child : Array Nat} {c : ℕ}
    {perm : Array Nat} (h : pChildOK K cert t child c perm = true) {n : ℕ} (hn : n + 1 ≤ t)
    (Q : ∀ i < cert.size, n ≤ (cert.getD i default).t →
      canReach (extA K (cert.getD i default).up) n) :
    canReach (extA K child) n := by
  unfold pChildOK at h
  split_ifs at h with ht
  · exact canReach_mono (by omega) (canReach_one_of_two_le_card (twoW_sound h))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, htc⟩, hp⟩, hr⟩ := h
    exact canReach_child_of_target hp hr (Q c hc (by omega))

theorem checkPos_sound {K T : ℕ} {cert : Array PEnt} (h : checkPos K T cert = true) :
    canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  simp only [checkPos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsz, hT⟩, hroot⟩, hall⟩ := h
  have Q : ∀ n, ∀ i < cert.size, n ≤ (cert.getD i default).t →
      canReach (extA K (cert.getD i default).up) n := by
    intro n
    induction n with
    | zero =>
      intro i hi _
      have hok := all_getD hall hi
      simp only [pEntOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact nonemptyW_sound hok.1.1.2
    | succ n ih =>
      intro i hi hti
      have hok := all_getD hall hi
      simp only [pEntOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨hs, _⟩, ha⟩, hb⟩, _⟩, hc1⟩, hc2⟩ := hok
      set e := cert.getD i default
      refine ⟨⟨e.a, ha⟩, ⟨e.b, hb⟩, ?_, ?_⟩
      · rw [← (closureAdd_spec e.up ⟨e.a, ha⟩ ⟨e.b, hb⟩ hs).2]
        exact pChildOK_sound hc1 hti ih
      · rw [← (closureAdd_spec e.up ⟨e.b, hb⟩ ⟨e.a, ha⟩ hs).2]
        exact pChildOK_sound hc2 hti ih
  have := Q T 0 hsz (by rw [hT])
  rwa [extA_root hroot] at this

/-! ### Negative certificates -/

theorem not_canReach_of_card_lt {K : ℕ} {E : Finset (Equiv.Perm (Fin K))} {n : ℕ}
    (h : E.card < 2 ^ n) : ¬ canReach E n :=
  fun hc => absurd (two_pow_le_card_of_canReach hc) (not_le.2 h)

theorem card_split {K : ℕ} (E : Finset (Equiv.Perm (Fin K))) {a b : Fin K} (hab : a ≠ b) :
    (E.filter fun σ => σ a < σ b).card + (E.filter fun σ => σ b < σ a).card = E.card := by
  have e : (E.filter fun σ => σ b < σ a) = E.filter fun σ => ¬ σ a < σ b := by
    refine Finset.filter_congr fun σ _ => ?_
    have hne : σ a ≠ σ b := fun h => hab (σ.injective h)
    constructor
    · intro h; exact not_lt.2 h.le
    · intro h; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
  rw [e, Finset.card_filter_add_card_filter_not]

/-- One item refutes the pair `{a, b}` of an entry. -/
theorem nItem_sound {K : ℕ} {cert : Array NEnt} {t' : ℕ} {up : Array Nat} (hs : up.size = K)
    {it : NItem} {a b : ℕ} (hpair : it.pairIs a b = true)
    (hok : nItemOK K cert (t' + 1) up (countA K up) it = true)
    (IH : ∀ i < cert.size, (cert.getD i default).t < t' + 1 →
      ¬ canReach (extA K (cert.getD i default).up) (cert.getD i default).t)
    (ha : a < K) (hb : b < K) :
    ¬ (canReach ((extA K up).filter fun σ => σ ⟨a, ha⟩ < σ ⟨b, hb⟩) t' ∧
        canReach ((extA K up).filter fun σ => σ ⟨b, hb⟩ < σ ⟨a, ha⟩) t') := by
  rintro ⟨h1, h2⟩
  cases it with
  | cnt a' b' =>
    simp only [NItem.pairIs, Bool.and_eq_true, beq_iff_eq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    simp only [nItemOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨_, _⟩, hne⟩, hmin⟩ := hok
    have hab : (⟨a', ha⟩ : Fin K) ≠ ⟨b', hb⟩ := fun h => hne (congrArg Fin.val h)
    have c1 := countA_eq_card K (closureAdd K up a' b')
    rw [(closureAdd_spec up ⟨a', ha⟩ ⟨b', hb⟩ hs).2] at c1
    have c0 := countA_eq_card K up
    have hsplit := card_split (extA K up) hab
    simp only [Nat.add_sub_cancel] at hmin
    rcases Nat.lt_or_ge (countA K (closureAdd K up a' b')) (countA K up - countA K (closureAdd K up a' b')) with hlt | hge
    · rw [min_eq_left hlt.le] at hmin
      exact not_canReach_of_card_lt (by rw [← c1]; exact hmin) h1
    · rw [min_eq_right hge] at hmin
      exact not_canReach_of_card_lt (by omega) h2
  | ref a' b' d c perm =>
    simp only [NItem.pairIs, Bool.and_eq_true, beq_iff_eq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    simp only [nItemOK, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨_, _⟩, hc⟩, htc⟩, hp⟩, hr⟩ := hok
    have hc := of_decide_eq_true hc
    have htc := of_decide_eq_true htc
    have hnot := IH c hc (by omega)
    apply hnot
    apply canReach_mono (by omega : (cert.getD c default).t ≤ t')
    by_cases hd : d = 0
    · rw [if_pos hd] at hr
      apply canReach_target_of_child hp hr
      rw [(closureAdd_spec up ⟨a', ha⟩ ⟨b', hb⟩ hs).2]; exact h1
    · rw [if_neg hd] at hr
      apply canReach_target_of_child hp hr
      rw [(closureAdd_spec up ⟨b', hb⟩ ⟨a', ha⟩ hs).2]; exact h2

theorem nEnt_sound {K : ℕ} {cert : Array NEnt} {en : NEnt} (hok : nEntOK K cert en = true)
    (IH : ∀ i < cert.size, (cert.getD i default).t < en.t →
      ¬ canReach (extA K (cert.getD i default).up) (cert.getD i default).t) :
    ¬ canReach (extA K en.up) en.t := by
  simp only [nEntOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hs, hrest⟩ := hok
  split_ifs at hrest with hE
  · simp only [decide_eq_true_eq] at hrest
    exact not_canReach_of_card_lt (by rw [← countA_eq_card]; exact hrest)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
    obtain ⟨⟨ht1, hcov⟩, hitems⟩ := hrest
    obtain ⟨t', ht'⟩ : ∃ t', en.t = t' + 1 := ⟨en.t - 1, by omega⟩
    rw [ht'] at hitems IH ⊢
    rintro ⟨x, y, hx, hy⟩
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨σ, hσ⟩ := canReach_nonempty hx
      simp at hσ
    by_cases hr1 : relA en.up x y = true
    · obtain ⟨σ, hσ⟩ := canReach_nonempty hy
      simp only [mem_filter] at hσ
      exact absurd (mem_extA.1 hσ.1 x y hr1) (not_lt.2 hσ.2.le)
    by_cases hr2 : relA en.up y x = true
    · obtain ⟨σ, hσ⟩ := canReach_nonempty hx
      simp only [mem_filter] at hσ
      exact absurd (mem_extA.1 hσ.1 y x hr2) (not_lt.2 hσ.2.le)
    -- incomparable pair: find its item
    have key : ∀ a b : Fin K, (a : ℕ) < b → relA en.up a b = false → relA en.up b a = false →
        ¬ (canReach ((extA K en.up).filter fun σ => σ a < σ b) t' ∧
          canReach ((extA K en.up).filter fun σ => σ b < σ a) t') := by
      intro a b hab h1 h2
      simp only [coversOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at hcov
      rcases hcov a a.2 b b.2 with ((h | h) | h) | h
      · omega
      · rw [h1] at h; exact absurd h (by simp)
      · rw [h2] at h; exact absurd h (by simp)
      · obtain ⟨it, hit, hpair⟩ := List.any_eq_true.1 h
        have hokit := List.all_eq_true.1 hitems it hit
        exact nItem_sound hs hpair hokit IH a.2 b.2
    rcases lt_or_gt_of_ne (fun h : (x : ℕ) = y => hxy (Fin.ext h)) with hlt | hlt
    · exact key x y hlt (by simpa using hr1) (by simpa using hr2) ⟨hx, hy⟩
    · exact key y x hlt (by simpa using hr2) (by simpa using hr1) ⟨hy, hx⟩

theorem checkNeg_sound {K T : ℕ} {cert : Array NEnt} (h : checkNeg K T cert = true) :
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  simp only [checkNeg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsz, hT⟩, hroot⟩, hall⟩ := h
  have P : ∀ n, ∀ i < cert.size, (cert.getD i default).t = n →
      ¬ canReach (extA K (cert.getD i default).up) (cert.getD i default).t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi htn
      exact nEnt_sound (all_getD hall hi) (fun j hj hlt => ih _ (htn ▸ hlt) j hj rfl)
  have := P T 0 hsz hT
  rwa [extA_root hroot, hT] at this

/-! ### Streaming form of the negative check -/

theorem getD_map_info (cert : Array NEnt) (c : ℕ) :
    (cert.map NEnt.info).getD c default = NEnt.info (cert.getD c default) := by
  by_cases hc : c < cert.size
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc,
      Array.getElem?_eq_getElem (show c < (cert.map NEnt.info).size by simpa using hc)]
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by simpa using hc), Array.getElem?_eq_none (by omega)]
    rfl

theorem nItemOK'_eq {K : ℕ} (cert : Array NEnt) (t : ℕ) (up : Array Nat) (e : ℕ) (it : NItem) :
    nItemOK' K (cert.map NEnt.info) t up e it = nItemOK K cert t up e it := by
  cases it with
  | cnt a b => rfl
  | ref a b d c perm =>
    simp only [nItemOK', nItemOK, getD_map_info, Array.size_map, NEnt.info]

theorem nItemOK'_fun {K : ℕ} (cert : Array NEnt) (t : ℕ) (up : Array Nat) (e : ℕ) :
    nItemOK' K (cert.map NEnt.info) t up e = nItemOK K cert t up e :=
  funext fun it => nItemOK'_eq cert t up e it

theorem nEntOK'_eq {K : ℕ} (cert : Array NEnt) (en : NEnt) :
    nEntOK' K (cert.map NEnt.info) en = nEntOK K cert en := by
  simp only [nEntOK', nEntOK, nItemOK'_fun]

theorem checkNegS_sound {K T : ℕ} {s : String} (h : checkNegS K T s = true) :
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  set lines := (s.splitOn "\n").drop 1 with hlines
  set ents := lines.filterMap parseNLine with hents
  have hmt : (lines.filterMap fun l => (parseNLine l).map NEnt.info).toArray =
      ents.toArray.map NEnt.info := by
    rw [hents, ← List.map_filterMap]; simp
  apply checkNeg_sound (cert := ents.toArray)
  unfold checkNegS at h
  simp only at h
  rw [← hlines, hmt] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hsz, hT⟩, hroot⟩, hall⟩ := h
  unfold checkNeg
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by simpa using hsz, ?_⟩, ?_⟩, ?_⟩
  · rw [getD_map_info] at hT; exact hT
  · rw [getD_map_info] at hroot; exact hroot
  · rw [Array.all_eq_true]
    intro i hi
    have hmem : ents.toArray[i] ∈ ents := by simp
    obtain ⟨l, hl, hpl⟩ := List.mem_filterMap.1 hmem
    have := hall l hl
    rw [hpl] at this
    rw [← nEntOK'_eq]
    exact this

theorem gNR_lt_of_checkNegS {K T : ℕ} {s : String} (h : checkNegS K T s = true) : gNR K < T := by
  by_contra hc
  exact checkNegS_sound h (canReach_univ_iff.2 (not_lt.1 hc))

/-! ### Chunked form (one `native_decide` per chunk of lines) -/

theorem parseNInfo_eq (l : String) : parseNInfo l = (parseNLine l).map NEnt.info := by
  simp only [parseNInfo, parseNLine, Option.map_map]
  rfl

theorem checkNegS_eq (K T : ℕ) (s : String) :
    checkNegS K T s = (negHeadOK K T (negInfo (negLines s)) &&
      (negLines s).all (lineOK K (negInfo (negLines s)))) := by
  have hmt : negInfo (negLines s) =
      ((negLines s).filterMap fun l => (parseNLine l).map NEnt.info).toArray := by
    simp only [negInfo, parseNInfo_eq]
  rw [hmt]
  rfl

theorem negChunks_sound {K T : ℕ} {s : String} {B n : ℕ} (hpos : 0 < n)
    (hn : (negLines s).length ≤ n * B) (h : ∀ i < n, negChunkOK K T s (i * B) B = true) :
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  apply checkNegS_sound (s := s)
  rw [checkNegS_eq]
  have h0 := h 0 hpos
  unfold negChunkOK at h0
  simp only [Bool.and_eq_true] at h0
  rw [Bool.and_eq_true]
  refine ⟨h0.1, List.all_eq_true.2 fun l hl => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with hb | hb
    · subst hb; rw [Nat.mul_zero] at hn; omega
    · exact hb
  have hi : j / B < n := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  have hc := h (j / B) hi
  unfold negChunkOK at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  apply hc.2
  have e : j - j / B * B = j % B := by rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  have hlt : j - j / B * B < B := e ▸ Nat.mod_lt j hB
  have hle : j / B * B ≤ j := Nat.div_mul_le_self j B
  rw [List.mem_iff_getElem]
  refine ⟨j - j / B * B, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega

theorem gNR_lt_of_negChunks {K T : ℕ} {s : String} {B n : ℕ} (hpos : 0 < n)
    (hn : (negLines s).length ≤ n * B) (h : ∀ i < n, negChunkOK K T s (i * B) B = true) :
    gNR K < T := by
  by_contra hc
  exact negChunks_sound hpos hn h (canReach_univ_iff.2 (not_lt.1 hc))

theorem negChunksMod_sound {K T : ℕ} {s : String} {n : ℕ} (hpos : 0 < n)
    (h : ∀ r < n, negChunkModOK K T s r n = true) :
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  apply checkNegS_sound (s := s)
  rw [checkNegS_eq]
  have h0 := h 0 hpos
  unfold negChunkModOK at h0
  simp only [Bool.and_eq_true] at h0
  rw [Bool.and_eq_true]
  refine ⟨h0.1, List.all_eq_true.2 fun l hl => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have hc := h (j % n) (Nat.mod_lt j hpos)
  unfold negChunkModOK at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hmem : ((negLines s)[j], j) ∈ (negLines s).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp [hj])
  have := hc.2 _ hmem
  simpa using this

theorem gNR_lt_of_negChunksMod {K T : ℕ} {s : String} {n : ℕ} (hpos : 0 < n)
    (h : ∀ r < n, negChunkModOK K T s r n = true) : gNR K < T := by
  by_contra hc
  exact negChunksMod_sound hpos h (canReach_univ_iff.2 (not_lt.1 hc))

/-! ### Consequences for `g(K)` -/

theorem le_gNR_of_checkPos {K T : ℕ} {cert : Array PEnt} (h : checkPos K T cert = true) :
    T ≤ gNR K :=
  canReach_univ_iff.1 (checkPos_sound h)

theorem gNR_lt_of_checkNeg {K T : ℕ} {cert : Array NEnt} (h : checkNeg K T cert = true) :
    gNR K < T := by
  by_contra hc
  exact checkNeg_sound h (canReach_univ_iff.2 (not_lt.1 hc))

/-- Upper bound by counting: `2^T > K!` forces `g(K) < T`. -/
theorem gNR_lt_of_factorial {K T : ℕ} (h : K.factorial < 2 ^ T) : gNR K < T := by
  by_contra hc
  have := two_pow_gNR_le (K := K)
  have : 2 ^ T ≤ 2 ^ gNR K := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)
  omega

end NoisyTournament.LB.G17

end
