import NoisyTournaments.P4.BBChecker
import NoisyTournaments.P4.VBStrat
import P4UKernel

/-!
# Upper-bound certificate checker: soundness (agent P4)

`verifyU_sound`: if `verifyU … levels vals = true` then `hDP N 0 ≤ v` (ranking) for every listed
`(N, v)`, for ANY certificate. `isOptimalR_of_ub`: an upper bound `v` that some explicit strategy
attains is the exact optimum.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

section Sound

variable {K : ℕ}

/-- Every positive entry of `L` bounds the ranking DP value from above. -/
def GoodU (b r : ℕ) (L : CLevel) : Prop :=
  ∀ (i k v : ℕ), L.keys[i]? = some k → L.vals[i]? = some v → 0 < v →
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (toNet K (unpackSt K b k)) ≤ v

lemma lookupU_good {b r : ℕ} {L : CLevel} (hL : GoodU (K := K) b r L) (k v : ℕ)
    (h : lookupC L k = v) (hv : 0 < v) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (toNet K (unpackSt K b k)) ≤ v := by
  obtain ⟨i, hk, hv'⟩ := lookupC_spec L k v h hv
  exact hL i k v hk hv' hv

variable {canon : St → St} {base1 : St → Option ℕ} {vb : ℕ → St → ℕ}
  (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
    ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
  (hbase1 : ∀ a : St, a.size = K * K → ∀ v, base1 a = some v →
    v = hDP (α := Equiv.Perm (Fin K)) RankCorrect 1 (toNet K a))
  (hvb : ∀ r (a : St), a.size = K * K → Antisymm (toNet K a) →
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (toNet K a) ≤ vb r a)

include hcanon hbase1 hvb in
lemma childU_spec {b r1 : ℕ} {L : CLevel} (hL : GoodU (K := K) b r1 L) (c : St)
    (hc : c.size = K * K) (v : ℕ) (h : childU K b canon base1 vb L r1 c = some v) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (toNet K c) ≤ v := by
  unfold childU at h
  by_cases h1 : r1 = 1
  · subst h1
    simp only [if_true] at h
    exact le_of_eq (hbase1 c hc v h).symm
  · rw [if_neg h1] at h
    by_cases hu : (unpackSt K b (packSt K b (canon c)) == canon c) = true
    · simp only [if_pos hu] at h
      split_ifs at h with hpos ha
      · simp only [Option.some.injEq] at h
        subst h
        have e1 := lookupU_good hL _ _ rfl hpos
        rw [beq_iff_eq.1 hu] at e1
        obtain ⟨-, π, hπ⟩ := hcanon c hc
        rw [hπ, hDP_relabel_R] at e1
        exact e1
      · simp only [Option.some.injEq] at h
        subst h
        exact hvb r1 c hc (antisym_of_antisymA ha)
    · simp only [if_neg hu] at h
      split_ifs at h with hpos ha
      · omega
      · simp only [Option.some.injEq] at h
        subst h
        exact hvb r1 c hc (antisym_of_antisymA ha)

include hcanon hbase1 hvb in
lemma pairU_spec {b r1 : ℕ} {L : CLevel} (hL : GoodU (K := K) b r1 L) (a : St)
    (ha : a.size = K * K) (x : Fin K × Fin K) (hx : x.1 < x.2) (t : ℕ)
    (h : pairU K b canon base1 vb L r1 a x = some t) :
    hGain (toNet K a) x.1 x.2 *
        hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.1 x.2)
      + hGain (toNet K a) x.2 x.1 *
        hDP (α := Equiv.Perm (Fin K)) RankCorrect r1 (addNet (toNet K a) x.2 x.1) ≤ t := by
  simp only [pairU, Option.bind_eq_bind, Option.pure_def] at h
  have hs1 : (addNetA K a x.1 x.2).size = K * K := by rw [size_addNetA, ha]
  have hs2 : (addNetA K a x.2 x.1).size = K * K := by rw [size_addNetA, ha]
  cases h1 : childU K b canon base1 vb L r1 (addNetA K a x.1 x.2) with
  | none => rw [h1] at h; simp at h
  | some v1 =>
    cases h2 : childU K b canon base1 vb L r1 (addNetA K a x.2 x.1) with
    | none => rw [h1, h2] at h; simp at h
    | some v2 =>
      rw [h1, h2] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      have s1 := childU_spec hcanon hbase1 hvb hL _ hs1 v1 h1
      have s2 := childU_spec hcanon hbase1 hvb hL _ hs2 v2 h2
      rw [toNet_addNetA ha (ne_of_lt hx)] at s1
      rw [toNet_addNetA ha (ne_of_lt hx).symm] at s2
      have g1 : gainA K a x.1 x.2 = hGain (toNet K a) x.1 x.2 := rfl
      have g2 : gainA K a x.2 x.1 = hGain (toNet K a) x.2 x.1 := rfl
      rw [g1, g2] at h
      rw [← h]
      exact add_le_add (Nat.mul_le_mul_left _ s1) (Nat.mul_le_mul_left _ s2)

lemma maxPairsU_le {b r1 : ℕ} {L : CLevel} {a : St} (g : Fin K × Fin K → ℕ) :
    ∀ (pl : List (Fin K × Fin K)) (m : ℕ),
      (∀ x ∈ pl, ∀ t, pairU K b canon base1 vb L r1 a x = some t → g x ≤ t) →
      entryU.maxPairsU K b canon base1 vb pl L r1 a = some m → listMax pl g ≤ m := by
  intro pl
  induction pl with
  | nil => intro m _ _; simp [listMax]
  | cons x pl ih =>
    intro m hg h
    have hc : entryU.maxPairsU K b canon base1 vb (x :: pl) L r1 a
        = maxStep (pairU K b canon base1 vb L r1 a x)
            (entryU.maxPairsU K b canon base1 vb pl L r1 a) := rfl
    rw [hc] at h
    cases ht : pairU K b canon base1 vb L r1 a x with
    | none => simp [ht, maxStep] at h
    | some t =>
      cases hm : entryU.maxPairsU K b canon base1 vb pl L r1 a with
      | none => simp [ht, hm, maxStep] at h
      | some m' =>
        simp only [ht, hm, maxStep, Option.some.injEq] at h
        have h1 : g x ≤ t := hg x (by simp) t ht
        have h2 : listMax pl g ≤ m' := ih m' (fun y hy => hg y (by simp [hy])) hm
        simp only [listMax, List.foldr_cons] at h2 ⊢
        rw [← h]
        exact max_le_max h1 h2

include hcanon hbase1 hvb in
lemma stepU_good (hK : 2 ≤ K) {b r1 par : ℕ} (hpar : 0 < par) {L : CLevel}
    (hL : GoodU (K := K) b r1 L) (kl : KeyLevel) :
    GoodU (K := K) b (r1 + 1) (stepU K b canon base1 vb (pairsLTList K) par r1 L kl) := by
  intro i k v hk hv hpos
  simp only [stepU, parMapA_eq par hpar, Array.getElem?_map] at hk hv
  rw [hk] at hv
  simp only [Option.map_some, Option.some.injEq, entryU] at hv
  split_ifs at hv with hs
  · cases hm : entryU.maxPairsU K b canon base1 vb (pairsLTList K) L r1 (unpackSt K b k) with
    | none => rw [hm] at hv; simp at hv; omega
    | some m =>
      rw [hm] at hv
      simp only [Option.getD_some] at hv
      subst hv
      rw [hDP_succ_eq_listMax RankCorrect hK]
      exact maxPairsU_le _ (pairsLTList K) m
        (fun x hx t ht => pairU_spec hcanon hbase1 hvb hL _ hs x (mem_pairsLTList.1 hx) t ht) hm
  · omega

include hcanon hbase1 hvb in
lemma runUpU_sound (hK : 2 ≤ K) {b par : ℕ} (hpar : 0 < par) (rootKey : ℕ) :
    ∀ (rest : List KeyLevel) (r : ℕ) (L : CLevel) (acc : List (ℕ × ℕ)),
      GoodU (K := K) b r L →
      ∀ nv ∈ runUpU K b canon base1 vb (pairsLTList K) par rootKey r L rest acc,
        nv ∈ acc ∨ (0 < nv.2 → hDP (α := Equiv.Perm (Fin K)) RankCorrect nv.1
          (toNet K (unpackSt K b rootKey)) ≤ nv.2) := by
  intro rest
  induction rest with
  | nil =>
    intro r L acc hL nv hnv
    simp only [runUpU, List.mem_cons] at hnv
    rcases hnv with rfl | h
    · exact Or.inr (fun hv => lookupU_good hL rootKey _ rfl hv)
    · exact Or.inl h
  | cons kl rest ih =>
    intro r L acc hL nv hnv
    simp only [runUpU] at hnv
    rcases ih (r + 1) _ _ (stepU_good hcanon hbase1 hvb hK hpar hL kl) nv hnv with h | h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (fun hv => lookupU_good hL rootKey _ rfl hv)
      · exact Or.inl h
    · exact Or.inr h

include hcanon hbase1 hvb in
/-- **Soundness of the upper-bound certificate checker** (ranking). -/
theorem verifyU_sound (hK : 2 ≤ K) {b par : ℕ} (hpar : 0 < par) {levels : List KeyLevel}
    {vals : List (ℕ × ℕ)} (h : verifyU K b canon base1 vb par levels vals = true) :
    ∀ nv ∈ vals, hDP (α := Equiv.Perm (Fin K)) RankCorrect nv.1 (fun _ _ => 0) ≤ nv.2 := by
  cases levels with
  | nil => simp [verifyU] at h
  | cons kl0 rest =>
    simp only [verifyU, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hroot, hv⟩ := h
    intro nv hnv
    obtain ⟨rv, hrv, ⟨hr1, hr2⟩, hr3⟩ := hv nv hnv
    have hE : GoodU (K := K) b 1 emptyLevel := by
      intro i k v hk; simp [emptyLevel] at hk
    have hb := stepU_good hcanon hbase1 hvb hK (r1 := 1) hpar hE kl0
    rcases runUpU_sound hcanon hbase1 hvb hK hpar _ rest 2 _ [] hb rv hrv with h | h
    · simp at h
    · have e := h hr2
      rw [hroot] at e
      obtain ⟨-, π, hπ⟩ := hcanon (zeroSt K) (by simp [zeroSt])
      rw [hπ, hDP_relabel_R, toNet_zeroSt, hr1] at e
      exact le_trans e hr3

end Sound

/-- An attained DP upper bound is the optimum. -/
theorem isOptimalR_of_ub {K N : ℕ} (hK : 2 ≤ K) (v : ℕ)
    (hub : hDP (α := Equiv.Perm (Fin K)) RankCorrect N (fun _ _ => 0) ≤ v)
    (t : Strategy K (Equiv.Perm (Fin K)) N)
    (ht : successR (2 / 3 : ℚ) t = (v : ℚ) / ((K.factorial : ℕ) * 3 ^ N : ℚ)) :
    IsOptimalR (2 / 3 : ℚ) K N ((v : ℚ) / ((K.factorial : ℕ) * 3 ^ N : ℚ)) := by
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin K)) RankCorrect hK N
  have hpos : (0 : ℚ) < ((K.factorial : ℕ) * 3 ^ N : ℚ) := by positivity
  have hle : (v : ℚ) / ((K.factorial : ℕ) * 3 ^ N : ℚ)
      ≤ (hDP (α := Equiv.Perm (Fin K)) RankCorrect N (fun _ _ => 0) : ℚ)
        / ((K.factorial : ℕ) * 3 ^ N : ℚ) := by
    rw [← ht]; exact h.1 t
  have hv : (hDP (α := Equiv.Perm (Fin K)) RankCorrect N (fun _ _ => 0) : ℚ) = v := by
    have h1 : (v : ℚ) ≤ hDP (α := Equiv.Perm (Fin K)) RankCorrect N (fun _ _ => 0) :=
      (div_le_div_iff_of_pos_right hpos).1 hle
    have h2 : (hDP (α := Equiv.Perm (Fin K)) RankCorrect N (fun _ _ => 0) : ℚ) ≤ v := by
      exact_mod_cast hub
    exact le_antisymm h2 h1
  unfold IsOptimalR
  rw [← hv]
  exact h

end NoisyTournament.Impl
