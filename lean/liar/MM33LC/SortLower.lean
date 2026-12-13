import MM33LCEval.SortCheck
import MM33LB.GCert.Count
import MM33LC.SortCert
import MM33LC.Bridge
import MM33LC.LiarOne

/-! # Lower bounds on the noiseless sorting number from a checked certificate

`Sorts t up`: the tree `t` returns `σ` on every order `σ` whose positions (`σ.symm`) extend the
poset `up`. `not_sorts`: no tree of height at most `r` sorts an accepted entry. The induction is
on the tree height; an unrelated pair splits the extensions into the two closed children
(`closureAdd_spec`), a relabelled child transports through `relabelTree`, and an entry or child
with more than `2^h` extensions is excluded by the leaf count. Uses LB's verified primitives
(`count_eq_card`, `closureAdd_spec`, `extA_child_eq`), copied unchanged from lean/bounds. -/
namespace MM33LC.SortLower

open NoisyTournament.LB.GCert Finset

variable {K : ℕ}

def Sorts (t : SortTree K) (up : Array ℕ) : Prop :=
  ∀ σ : Order K, σ.symm ∈ extA K up → t.truthfulOutput σ = σ

/-! ## Leaf counting -/

theorem card_le_of_sorts {t : SortTree K} {up : Array ℕ} (h : Sorts t up) :
    (extA K up).card ≤ 2 ^ t.height := by
  have h1 : (extA K up).card ≤ t.labels.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun ρ => ρ⁻¹)
    · intro ρ hρ
      have hr : (ρ⁻¹).symm ∈ extA K up := by simpa [Equiv.Perm.inv_def] using hρ
      have := h ρ⁻¹ hr
      simp only [Finset.mem_coe, List.mem_toFinset]
      rw [← this]
      exact t.truthfulOutput_mem_labels ρ⁻¹
    · intro a _ b _ hab
      exact inv_injective hab
  exact h1.trans ((List.toFinset_card_le _).trans t.labels_length_le)

theorem tout_ask (q : Query K) (y z : SortTree K) (σ : Order K) :
    (Tree.ask q y z).truthfulOutput σ = if q.answer σ then y.truthfulOutput σ else z.truthfulOutput σ := by
  unfold Tree.truthfulOutput
  rw [MM33LC.LiarOne.eval_ask]
  have hs : MM33LC.LiarOne.shift (Tree.truthful σ) = Tree.truthful σ := rfl
  have h0 : Tree.truthful σ 0 q = q.answer σ := rfl
  rw [hs, h0]
  by_cases h : q.answer σ = true <;> simp [h]

/-! ## Relabelling a tree by a permutation of the players -/

/-- Ask `(P a, P b)` for `(a, b)` and output `P * o` for `o`. -/
def relabelTree (P : Equiv.Perm (Fin K)) : SortTree K → SortTree K
  | .leaf o => .leaf (P * o)
  | .ask q y z =>
    if h : P q.val.1 < P q.val.2 then .ask ⟨(P q.val.1, P q.val.2), h⟩ (relabelTree P y) (relabelTree P z)
    else .ask ⟨(P q.val.2, P q.val.1), lt_of_le_of_ne (le_of_not_gt h)
      (fun e => (ne_of_lt q.property) (P.injective e.symm))⟩ (relabelTree P z) (relabelTree P y)

theorem relabelTree_height (P : Equiv.Perm (Fin K)) : ∀ t : SortTree K,
    (relabelTree P t).height = t.height
  | .leaf _ => rfl
  | .ask q y z => by
    unfold relabelTree
    split <;> simp [Tree.height, relabelTree_height P y, relabelTree_height P z, max_comm]

theorem symm_inv_mul (P τ : Equiv.Perm (Fin K)) (x : Fin K) :
    (P⁻¹ * τ).symm x = τ.symm (P x) := by
  simp [Equiv.Perm.inv_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

theorem relabelTree_output (P : Equiv.Perm (Fin K)) : ∀ (t : SortTree K) (τ : Order K),
    (relabelTree P t).truthfulOutput τ = P * t.truthfulOutput (P⁻¹ * τ)
  | .leaf o, τ => rfl
  | .ask q y z, τ => by
    have hans : q.answer (P⁻¹ * τ) = decide (τ.symm (P q.val.1) < τ.symm (P q.val.2)) := by
      simp only [Query.answer, symm_inv_mul]
    unfold relabelTree
    split
    · rename_i h
      rw [tout_ask, tout_ask]
      have h1 : Query.answer (⟨(P q.val.1, P q.val.2), h⟩ : Query K) τ = q.answer (P⁻¹ * τ) := by
        rw [hans]; rfl
      rw [h1]
      cases q.answer (P⁻¹ * τ)
      · exact relabelTree_output P z τ
      · exact relabelTree_output P y τ
    · rename_i h
      rw [tout_ask, tout_ask]
      have hne : τ.symm (P q.val.2) ≠ τ.symm (P q.val.1) := fun e =>
        (ne_of_lt q.property) (P.injective (τ.symm.injective e)).symm
      have h1 : Query.answer (⟨(P q.val.2, P q.val.1), lt_of_le_of_ne (le_of_not_gt h)
          (fun e => (ne_of_lt q.property) (P.injective e.symm))⟩ : Query K) τ =
          !(q.answer (P⁻¹ * τ)) := by
        rw [hans]
        simp only [Query.answer]
        by_cases hc : τ.symm (P q.val.1) < τ.symm (P q.val.2)
        · simp [hc, not_lt_of_gt hc]
        · have : τ.symm (P q.val.2) < τ.symm (P q.val.1) := lt_of_le_of_ne (le_of_not_gt hc) hne
          simp [hc, this]
      rw [h1]
      cases q.answer (P⁻¹ * τ)
      · exact relabelTree_output P z τ
      · exact relabelTree_output P y τ

/-- A tree sorting a child sorts its relabelled target. -/
theorem sorts_relabel {child perm target : Array ℕ} (hp : permOK K perm = true)
    (hr : relabelOK K child perm target = true) {t : SortTree K} (h : Sorts t child) :
    Sorts (relabelTree (permOf K perm hp) t) target := by
  intro τ hτ
  set P := permOf K perm hp
  rw [relabelTree_output]
  have hc : (P⁻¹ * τ).symm ∈ extA K child := by
    rw [extA_child_eq hp hr, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have : (P⁻¹ * τ).symm * P⁻¹ = τ.symm := by
      ext x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, symm_inv_mul]
      simp [Equiv.Perm.inv_def]
    rw [this]
    exact hτ
  rw [h _ hc, ← mul_assoc, mul_inv_cancel, one_mul]

/-! ## Splitting at a query -/

theorem sorts_left {t₁ t₂ : SortTree K} {q : Query K} {up : Array ℕ} (hs : up.size = K)
    (h : Sorts (.ask q t₁ t₂) up) : Sorts t₁ (closureAdd K up q.val.1 q.val.2) := by
  intro σ hσ
  rw [(closureAdd_spec up q.val.1 q.val.2 hs).2, mem_filter] at hσ
  have := h σ hσ.1
  have ha : q.answer σ = true := decide_eq_true hσ.2
  rw [tout_ask, ha] at this
  exact this

theorem sorts_right {t₁ t₂ : SortTree K} {q : Query K} {up : Array ℕ} (hs : up.size = K)
    (h : Sorts (.ask q t₁ t₂) up) : Sorts t₂ (closureAdd K up q.val.2 q.val.1) := by
  intro σ hσ
  rw [(closureAdd_spec up q.val.2 q.val.1 hs).2, mem_filter] at hσ
  have := h σ hσ.1
  have ha : q.answer σ = false := decide_eq_false (not_lt_of_gt hσ.2)
  rw [tout_ask, ha] at this
  exact this

theorem sorts_of_rel_left {t₁ t₂ : SortTree K} {q : Query K} {up : Array ℕ}
    (hrel : relA up q.val.1 q.val.2 = true) (h : Sorts (.ask q t₁ t₂) up) : Sorts t₁ up := by
  intro σ hσ
  have := h σ hσ
  have ha : q.answer σ = true := decide_eq_true ((mem_extA.mp hσ) q.val.1 q.val.2 hrel)
  rw [tout_ask, ha] at this
  exact this

theorem sorts_of_rel_right {t₁ t₂ : SortTree K} {q : Query K} {up : Array ℕ}
    (hrel : relA up q.val.2 q.val.1 = true) (h : Sorts (.ask q t₁ t₂) up) : Sorts t₂ up := by
  intro σ hσ
  have := h σ hσ
  have ha : q.answer σ = false :=
    decide_eq_false (not_lt_of_gt ((mem_extA.mp hσ) q.val.2 q.val.1 hrel))
  rw [tout_ask, ha] at this
  exact this

theorem leaf_not_sorts {o : Order K} {up : Array ℕ} (h2 : 2 ≤ (extA K up).card) :
    ¬ Sorts (.leaf o) up := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  have h1 := h a.symm (by simpa using ha)
  have h2 := h b.symm (by simpa using hb)
  simp only [Tree.truthfulOutput, Tree.eval] at h1 h2
  exact hab (by simpa using congrArg Equiv.symm (h1.symm.trans h2))

/-! ## Soundness -/

theorem mem_pairsK {a b : ℕ} (hab : a < b) (hb : b < K) : (a, b) ∈ pairsK K := by
  simp only [pairsK, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨a, by omega, b, ⟨by omega, hab⟩, rfl, rfl⟩

theorem not_sorts {T : ℕ} {cert : Array SEnt} (hc : checkS K T cert = true) :
    ∀ (n : ℕ) (t : SortTree K), t.height ≤ n → ∀ (k : ℕ) (hk : k < cert.size),
      t.height ≤ cert[k].r → ¬ Sorts t cert[k].up := by
  have hall : ∀ k (hk : k < cert.size), entOK K cert cert[k] = true := by
    intro k hk
    unfold checkS at hc
    split at hc
    · simp only [Bool.and_eq_true, Array.all_eq_true] at hc
      exact hc.2 k hk
    · simp at hc
  intro n
  induction n with
  | zero =>
    intro t ht k hk htr hs
    have he := hall k hk
    simp only [entOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    have hcard := card_le_of_sorts hs
    rw [← count_eq_card] at hcard
    have h0 : t.height = 0 := by omega
    rcases he.2 with h1 | ⟨⟨h2, h3⟩, _⟩
    · have : 2 ^ t.height ≤ 2 ^ cert[k].r := Nat.pow_le_pow_right (by norm_num) htr
      omega
    · rw [h0] at hcard
      omega
  | succ m ih =>
    intro t ht k hk htr hs
    have he := hall k hk
    simp only [entOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    obtain ⟨hsize, he⟩ := he
    have hcard := card_le_of_sorts hs
    rw [← count_eq_card] at hcard
    rcases he with h1 | ⟨⟨h2, hr1⟩, hpairs⟩
    · have : 2 ^ t.height ≤ 2 ^ cert[k].r := Nat.pow_le_pow_right (by norm_num) htr
      omega
    · cases t with
      | leaf o =>
        rw [count_eq_card] at h2
        exact leaf_not_sorts h2 hs
      | ask q y z =>
        simp only [Tree.height] at ht htr
        have hyh : y.height ≤ m := by omega
        have hzh : z.height ≤ m := by omega
        have hyr : y.height ≤ cert[k].r - 1 := by omega
        have hzr : z.height ≤ cert[k].r - 1 := by omega
        have hq := hpairs (q.val.1.val, q.val.2.val) (mem_pairsK q.property q.val.2.isLt)
        simp only [pairOK, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq] at hq
        rcases hq with ((hl | hr) | ((h0 | h1) | ⟨w, -, ⟨hwi, hwj⟩, hw⟩))
        · exact ih y hyh k hk (by omega) (sorts_of_rel_left hl hs)
        · exact ih z hzh k hk (by omega) (sorts_of_rel_right hr hs)
        · have hy := card_le_of_sorts (sorts_left hsize hs)
          rw [← count_eq_card] at hy
          have : 2 ^ y.height ≤ 2 ^ (cert[k].r - 1) := Nat.pow_le_pow_right (by norm_num) hyr
          omega
        · have hz := card_le_of_sorts (sorts_right hsize hs)
          rw [← count_eq_card] at hz
          have : 2 ^ z.height ≤ 2 ^ (cert[k].r - 1) := Nat.pow_le_pow_right (by norm_num) hzr
          omega
        · unfold witOK at hw
          split at hw
          · rename_i tgt htgt
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            obtain ⟨⟨hp, hrel⟩, hle⟩ := hw
            have hidx : w.idx < cert.size := by
              rcases Array.getElem?_eq_some_iff.mp htgt with ⟨h, _⟩
              exact h
            have htg : cert[w.idx] = tgt := by
              rcases Array.getElem?_eq_some_iff.mp htgt with ⟨h, e⟩
              exact e
            cases hside : w.side
            · rw [hside] at hrel
              simp only [Bool.false_eq_true, ite_false] at hrel
              have hsy := sorts_relabel hp hrel (sorts_left hsize hs)
              rw [← htg] at hsy
              exact ih _ (by rw [relabelTree_height]; exact hyh) w.idx hidx
                (by rw [relabelTree_height, htg]; omega) hsy
            · rw [hside] at hrel
              simp only [ite_true] at hrel
              have hsz := sorts_relabel hp hrel (sorts_right hsize hs)
              rw [← htg] at hsz
              exact ih _ (by rw [relabelTree_height]; exact hzh) w.idx hidx
                (by rw [relabelTree_height, htg]; omega) hsz
          · simp at hw

/-- An accepted certificate with root depth `T` shows `T < S K`. -/
theorem lt_S_of_check {T : ℕ} {cert : Array SEnt} (hc : checkS K T cert = true) : T < S K := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨t, ht, hn⟩ := S_attained K
  have hc' := hc
  unfold checkS at hc'
  split at hc'
  · rename_i e0 he0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨⟨⟨hr, hsz⟩, hroot⟩, -⟩ := hc'
    have h0 : 0 < cert.size := by
      rcases Array.getElem?_eq_some_iff.mp he0 with ⟨h, _⟩
      exact h
    have he : cert[0] = e0 := by
      rcases Array.getElem?_eq_some_iff.mp he0 with ⟨h, e⟩
      exact e
    apply not_sorts hc t.height t le_rfl 0 h0 (by rw [he, hr]; omega)
    intro σ _
    exact hn σ
  · simp at hc'

end MM33LC.SortLower
