import NoisyTournaments.P4.StateVB
import NoisyTournaments.P4.CChecker
import P4BKernel

/-!
# Branch-and-bound certificate checker: soundness (agent P4)

`verifyBB_sound`: if `verifyBB K b canon (phiRFast K (aboveTable K)) (vbNat (aboveTable K)
(binomTable R)) par levels vals = true`, then `hDP N 0 = v` (ranking) for every `(N, v)` listed,
for ANY certificate levels. Every game of every entry is either exact (both children exact) or
bounded above through the state volume bound (`vbNat_ge`: `hDP r d ≤ vbNat r a`); the entry value is
the best exact game and is accepted only if no bounded game exceeds it.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

/-! ## The native volume bound is a volume bound -/

lemma chooseNat_eq : ∀ n k, chooseNat n k = n.choose k
  | _, 0 => by simp [chooseNat]
  | 0, k + 1 => by simp [chooseNat]
  | n + 1, k + 1 => by
    rw [chooseNat, chooseNat_eq n k, chooseNat_eq n (k + 1), Nat.choose_succ_succ]

lemma chooseT_binom (R r t : ℕ) : chooseT (binomTable R) r t = r.choose t := by
  unfold chooseT
  split_ifs with h
  · by_cases hr : r < R + 1
    · have h1 : (binomTable R)[r]? = some (Array.ofFn (n := r + 1) (fun t => chooseNat r t.val)) := by
        simp [binomTable, hr]
      rw [h1, Option.getD_some]
      have h2 : (Array.ofFn (n := r + 1) (fun t : Fin (r + 1) => chooseNat r t.val))[t]?
          = some (chooseNat r t) := by simp [show t < r + 1 by omega]
      rw [h2, Option.getD_some, chooseNat_eq]
    · have h1 : (binomTable R)[r]? = none := by simp [binomTable]; omega
      rw [h1]
      simp [chooseNat_eq]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma expsOf_eq {K : ℕ} {a : St} (ha : a.size = K * K) :
    expsOf (aboveTable K) a = (permList K).map (fun σ => agree σ (toNet K a)) := by
  simp only [expsOf, aboveTable, List.map_map]
  refine List.map_congr_left (fun σ _ => ?_)
  exact aboveSum_eq ha σ

lemma levelNat_eq {K : ℕ} {a : St} (ha : a.size = K * K) (R r E j : ℕ) :
    levelNat (expsOf (aboveTable K) a) (binomTable R) r E j
      = ∑ σ : Equiv.Perm (Fin K), (if agree σ (toNet K a) ≤ E - j
          then r.choose (E - j - agree σ (toNet K a)) else 0) := by
  rw [levelNat, foldl_add_eq, zero_add, expsOf_eq ha, List.map_map, sum_perm_eq_list]
  congr 1
  refine List.map_congr_left (fun σ _ => ?_)
  simp only [Function.comp_apply, chooseT_binom]

lemma greedyGo_eq (exps : List ℕ) (bt : Array (Array ℕ)) (r E : ℕ) :
    ∀ (fuel j rem : ℕ), greedyGo exps bt r E fuel j rem
      = ∑ i ∈ range fuel, min (levelNat exps bt r E (j + i))
          (rem - min rem (∑ l ∈ range i, levelNat exps bt r E (j + l))) * 2 ^ (E - (j + i)) := by
  intro fuel
  induction fuel with
  | zero => intro j rem; simp [greedyGo]
  | succ fuel ih =>
    intro j rem
    rw [Finset.sum_range_succ']
    by_cases h0 : rem = 0
    · subst h0
      simp [greedyGo]
    · show (if rem = 0 then 0 else
          min (levelNat exps bt r E j) rem * 2 ^ (E - j)
            + greedyGo exps bt r E fuel (j + 1) (rem - min (levelNat exps bt r E j) rem)) = _
      rw [if_neg h0, ih (j + 1), add_comm]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_range_succ' (fun l => levelNat exps bt r E (j + l)) i]
        have hs : ∑ l ∈ range i, levelNat exps bt r E (j + (l + 1))
            = ∑ l ∈ range i, levelNat exps bt r E (j + 1 + l) :=
          Finset.sum_congr rfl (fun l _ => by rw [show j + (l + 1) = j + 1 + l by omega])
        rw [hs, show j + (i + 1) = j + 1 + i by omega]
        simp only [Nat.add_zero]
        congr 2
        omega
      · simp

lemma le_listMax {β : Type} (l : List β) (f : β → ℕ) (x : β) (hx : x ∈ l) : f x ≤ listMax l f := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [listMax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

lemma listMax_le {β : Type} (l : List β) (f : β → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    listMax l f ≤ c := by
  induction l with
  | nil => simp [listMax]
  | cons y l ih =>
    simp only [listMax, List.foldr_cons] at ih ⊢
    exact max_le (h y (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma listMax_attained {β : Type} (l : List β) (f : β → ℕ) (h : 0 < listMax l f) :
    ∃ x ∈ l, f x = listMax l f := by
  induction l with
  | nil => simp [listMax] at h
  | cons y l ih =>
    simp only [listMax, List.foldr_cons] at ih h ⊢
    by_cases hy : listMax l f ≤ f y
    · exact ⟨y, by simp, by simp only [listMax] at hy; omega⟩
    · have h' : 0 < listMax l f := by omega
      obtain ⟨x, hx, e⟩ := ih h'
      refine ⟨x, by simp [hx], ?_⟩
      simp only [listMax] at hy e ⊢
      omega

/-- **The native state volume bound** is an upper bound on the ranking DP value. -/
theorem vbNat_ge {K : ℕ} (hK : 2 ≤ K) (R r : ℕ) (a : St) (ha : a.size = K * K)
    (hd : Antisymm (toNet K a)) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (toNet K a)
      ≤ vbNat (aboveTable K) (binomTable R) r a := by
  set E := (expsOf (aboveTable K) a).foldr max 0 + r with hEdef
  have hE : ∀ σ : Equiv.Perm (Fin K), agree σ (toNet K a) + r ≤ E := by
    intro σ
    have hmem : agree σ (toNet K a) ∈ expsOf (aboveTable K) a := by
      rw [expsOf_eq ha]; exact List.mem_map.2 ⟨σ, mem_permList σ, rfl⟩
    have := le_listMax (expsOf (aboveTable K) a) id _ hmem
    simp only [listMax, id] at this
    have e : (expsOf (aboveTable K) a).foldr (fun x acc => max x acc) 0
        = (expsOf (aboveTable K) a).foldr max 0 := rfl
    omega
  refine le_trans (hDP_R_le_vbGreedy hK r (toNet K a) hd E hE) (le_of_eq ?_)
  unfold vbNat vbGreedy
  simp only [← hEdef]
  rw [greedyGo_eq]
  simp only [zero_add]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsum : ∑ l ∈ range i, vbLevel (toNet K a) r E l
      = ∑ l ∈ range i, levelNat (expsOf (aboveTable K) a) (binomTable R) r E l := by
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' : l ≤ E := by have := Finset.mem_range.mp hl; omega
    rw [vbLevel_eq _ r E l hl' hE, levelNat_eq ha]
  rw [hsum, vbLevel_eq _ r E i hi' hE, levelNat_eq ha]

/-! ## Certificate soundness -/

section Sound

variable {K : ℕ}

variable {canon : St → St} {base1 : St → Option ℕ} {vb : ℕ → St → ℕ}
  (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
    ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
  (hbase1 : ∀ a : St, a.size = K * K → ∀ v, base1 a = some v →
    v = hDP (α := Equiv.Perm (Fin K)) RankCorrect 1 (toNet K a))
  (hvb : ∀ r (a : St), a.size = K * K → Antisymm (toNet K a) →
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (toNet K a) ≤ vb r a)

include hcanon hbase1 hvb in
lemma childBB_spec {b r1 : ℕ} {L : CLevel}
    (hL : GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b r1 L) (c : St)
    (hc : c.size = K * K) (v : ℕ) (e : Bool) (h : childBB K b canon base1 vb L r1 c = some (v, e)) :
    (e = true → hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (toNet K c) = v) ∧
      hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (toNet K c) ≤ v := by
  unfold childBB at h
  by_cases h1 : r1 = 1
  · subst h1
    simp only [if_true] at h
    cases hb : base1 c with
    | none => rw [hb] at h; simp at h
    | some w =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := hbase1 c hc _ hb
      exact ⟨fun _ => this.symm, le_of_eq this.symm⟩
  · rw [if_neg h1] at h
    by_cases hu : (unpackSt K b (packSt K b (canon c)) == canon c) = true
    · simp only [if_pos hu] at h
      split_ifs at h with hpos ha
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := lookup_good (K := K) RankCorrect hL _ _ rfl hpos
        rw [beq_iff_eq.1 hu] at e1
        obtain ⟨-, π, hπ⟩ := hcanon c hc
        rw [hπ, hDP_relabel_R] at e1
        exact ⟨fun _ => e1, le_of_eq e1⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun h => by simp at h, hvb r1 c hc (antisym_of_antisymA ha)⟩
    · simp only [if_neg hu] at h
      split_ifs at h with hpos ha
      · omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun h => by simp at h, hvb r1 c hc (antisym_of_antisymA ha)⟩

include hcanon hbase1 hvb in
lemma pairBB_spec {b r1 : ℕ} {L : CLevel}
    (hL : GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b r1 L) (a : St)
    (ha : a.size = K * K) (x : Fin K × Fin K) (hx : x.1 < x.2) (t : ℕ) (e : Bool)
    (h : pairBB K b canon base1 vb L r1 a x = some (t, e)) :
    (e = true → hGain (toNet K a) x.1 x.2 *
        hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.1 x.2)
      + hGain (toNet K a) x.2 x.1 *
        hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.2 x.1) = t) ∧
    hGain (toNet K a) x.1 x.2 *
        hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.1 x.2)
      + hGain (toNet K a) x.2 x.1 *
        hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.2 x.1) ≤ t := by
  simp only [pairBB, Option.bind_eq_bind, Option.pure_def] at h
  have hs1 : (addNetA K a x.1 x.2).size = K * K := by rw [size_addNetA, ha]
  have hs2 : (addNetA K a x.2 x.1).size = K * K := by rw [size_addNetA, ha]
  cases h1 : childBB K b canon base1 vb L r1 (addNetA K a x.1 x.2) with
  | none => rw [h1] at h; simp at h
  | some p1 =>
    cases h2 : childBB K b canon base1 vb L r1 (addNetA K a x.2 x.1) with
    | none => rw [h1, h2] at h; simp at h
    | some p2 =>
      rw [h1, h2] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ht, he⟩ := h
      obtain ⟨v1, e1⟩ := p1
      obtain ⟨v2, e2⟩ := p2
      have s1 := childBB_spec hcanon hbase1 hvb hL _ hs1 v1 e1 h1
      have s2 := childBB_spec hcanon hbase1 hvb hL _ hs2 v2 e2 h2
      rw [toNet_addNetA ha (ne_of_lt hx)] at s1
      rw [toNet_addNetA ha (ne_of_lt hx).symm] at s2
      have g1 : gainA K a x.1 x.2 = hGain (toNet K a) x.1 x.2 := rfl
      have g2 : gainA K a x.2 x.1 = hGain (toNet K a) x.2 x.1 := rfl
      rw [g1, g2] at ht
      constructor
      · intro hee
        rw [← he] at hee
        simp only [Bool.and_eq_true] at hee
        rw [s1.1 hee.1, s2.1 hee.2, ← ht]
      · rw [← ht]
        exact add_le_add (Nat.mul_le_mul_left _ s1.2) (Nat.mul_le_mul_left _ s2.2)

include hcanon hbase1 hvb in
lemma nodeBB_spec (hK : 2 ≤ K) {b r1 : ℕ} {L : CLevel}
    (hL : GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b r1 L) (a : St)
    (ha : a.size = K * K) (v : ℕ) (h : nodeBB K b canon base1 vb (pairsLTList K) L r1 a = v)
    (hv : 0 < v) : hDP (α := Equiv.Perm (Fin K)) RankCorrect (r1 + 1) (toNet K a) = v := by
  simp only [nodeBB] at h
  split_ifs at h with hok
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hall, hle⟩ := hok
    subst h
    set res := (pairsLTList K).map (fun x => pairBB K b canon base1 vb L r1 a x) with hres
    rw [hDP_succ_eq_listMax RankCorrect hK]
    apply le_antisymm
    · refine listMax_le _ _ _ (fun x hx => ?_)
      have hmem : pairBB K b canon base1 vb L r1 a x ∈ res := List.mem_map.2 ⟨x, hx, rfl⟩
      have hsome := hall _ hmem
      obtain ⟨⟨t, e⟩, hp⟩ := Option.isSome_iff_exists.1 hsome
      have s := pairBB_spec hcanon hbase1 hvb hL a ha x (mem_pairsLTList.1 hx) t e hp
      cases e with
      | true =>
        have := le_listMax res exPart _ hmem
        rw [hp] at this
        simp only [exPart] at this
        exact le_trans s.2 this
      | false =>
        have := le_listMax res ubPart _ hmem
        rw [hp] at this
        simp only [ubPart] at this
        exact le_trans s.2 (le_trans this hle)
    · obtain ⟨o, ho, heq⟩ := listMax_attained res exPart hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      cases hp : pairBB K b canon base1 vb L r1 a x with
      | none => rw [hp] at heq; simp only [exPart] at heq; omega
      | some p =>
        obtain ⟨t, e⟩ := p
        rw [hp] at heq
        cases e with
        | false => simp only [exPart] at heq; omega
        | true =>
          simp only [exPart] at heq
          have s := pairBB_spec hcanon hbase1 hvb hL a ha x (mem_pairsLTList.1 hx) t true hp
          rw [← heq, ← s.1 rfl]
          exact le_listMax (pairsLTList K) (fun x : Fin K × Fin K =>
            hGain (toNet K a) x.1 x.2 *
              hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.1 x.2)
            + hGain (toNet K a) x.2 x.1 *
              hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.2 x.1)) x hx
  · omega

include hcanon hbase1 hvb in
lemma stepBB_good (hK : 2 ≤ K) {b r1 par : ℕ} (hpar : 0 < par) {L : CLevel}
    (hL : GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b r1 L) (kl : KeyLevel) :
    GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b (r1 + 1)
      (stepBB K b canon base1 vb (pairsLTList K) par r1 L kl) := by
  intro i k v hk hv hpos
  simp only [stepBB, parMapA_eq par hpar, Array.getElem?_map] at hk hv
  rw [hk] at hv
  simp only [Option.map_some, Option.some.injEq, entryBB] at hv
  split_ifs at hv with hs
  · exact nodeBB_spec hcanon hbase1 hvb hK hL _ hs v hv hpos
  · omega

include hcanon hbase1 hvb in
lemma runUpBB_sound (hK : 2 ≤ K) {b par : ℕ} (hpar : 0 < par) (rootKey : ℕ) :
    ∀ (rest : List KeyLevel) (r : ℕ) (L : CLevel) (acc : List (ℕ × ℕ)),
      GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b r L →
      ∀ nv ∈ runUpBB K b canon base1 vb (pairsLTList K) par rootKey r L rest acc,
        nv ∈ acc ∨ (0 < nv.2 → hDP (α := Equiv.Perm (Fin K)) RankCorrect nv.1
          (toNet K (unpackSt K b rootKey)) = nv.2) := by
  intro rest
  induction rest with
  | nil =>
    intro r L acc hL nv hnv
    simp only [runUpBB, List.mem_cons] at hnv
    rcases hnv with rfl | h
    · exact Or.inr (fun hv => lookup_good (K := K) RankCorrect hL rootKey _ rfl hv)
    · exact Or.inl h
  | cons kl rest ih =>
    intro r L acc hL nv hnv
    simp only [runUpBB] at hnv
    rcases ih (r + 1) _ _ (stepBB_good hcanon hbase1 hvb hK hpar hL kl) nv hnv with h | h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (fun hv => lookup_good (K := K) RankCorrect hL rootKey _ rfl hv)
      · exact Or.inl h
    · exact Or.inr h

include hcanon hbase1 hvb in
/-- **Soundness of the branch-and-bound certificate checker** (ranking). -/
theorem verifyBB_sound (hK : 2 ≤ K) {b par : ℕ} (hpar : 0 < par) {levels : List KeyLevel}
    {vals : List (ℕ × ℕ)} (h : verifyBB K b canon base1 vb par levels vals = true) :
    ∀ nv ∈ vals, hDP (α := Equiv.Perm (Fin K)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 := by
  cases levels with
  | nil => simp [verifyBB] at h
  | cons kl0 rest =>
    simp only [verifyBB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨hroot, hv⟩ := h
    intro nv hnv
    obtain ⟨hpos, hmem⟩ := hv nv hnv
    have hE : GoodC (K := K) (α := Equiv.Perm (Fin K)) RankCorrect b 1 emptyLevel := by
      intro i k v hk; simp [emptyLevel] at hk
    have hb := stepBB_good hcanon hbase1 hvb hK (r1 := 1) hpar hE kl0
    rcases runUpBB_sound hcanon hbase1 hvb hK hpar _ rest 2 _ [] hb nv hmem with h | h
    · simp at h
    · have e := h hpos
      rw [hroot] at e
      obtain ⟨-, π, hπ⟩ := hcanon (zeroSt K) (by simp [zeroSt])
      rw [hπ, hDP_relabel_R, toNet_zeroSt] at e
      exact e

end Sound

end NoisyTournament.Impl
