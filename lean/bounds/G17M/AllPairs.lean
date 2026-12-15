module

public import G17M.CountU
public import G17MCore.AllPairs

/-! Module copy (namespace `...G17`) of `MM33P3/GCert/AllPairs.lean` for the sharded g(17) certificate. -/

/-!
# Soundness of the all-pairs counter

Part 1 (combinatorics): splitting a linear extension at `a` (`decomp_le`). For a set `S` of
downsets `D` with `a, b ∉ D` and `a` minimal outside `D`,
`Σ_{D ∈ S} e(P|D) · e(P|(Dᶜ \ {a})) ≤ #{σ | σ a < σ b}` (the map `(D, l₁, l₂) ↦ l₁ ++ a :: l₂` is an
injection into the extensions with `a` before `b`). Reversed orders (`card_VL_flip_le`).

Part 2 (the computation): `pairTab` sums those terms over all masks, with memo values that never
exceed the true counts, so `N[a*K + b] ≤ #{σ ∈ extA | σ a < σ b}` (`pairTab_le`). Hence each count
item accepted by `nItemOKA` is accepted by LB's `nItemOKL`, `nEntOKA → nEntOKL`, and the shard and
top checks with the all-pairs counter are sound (`shard_soundA`, `gNR_lt_of_topA`).
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

variable {K : ℕ}

theorem append_cons_inj {α : Type*} {x : α} : ∀ {l1 l1' l2 l2' : List α}, x ∉ l1 → x ∉ l1' →
    l1 ++ x :: l2 = l1' ++ x :: l2' → l1 = l1' ∧ l2 = l2'
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: _, _, _, _, h1', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [h.1]; exact List.mem_cons_self) h1'
  | y :: _, [], _, _, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by rw [← h.1]; exact List.mem_cons_self) h1
  | y :: l1, z :: l1', _, _, h1, h1', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := append_cons_inj (fun hx => h1 (List.mem_cons_of_mem _ hx))
        (fun hx => h1' (List.mem_cons_of_mem _ hx)) h
      exact ⟨by rw [this.1], this.2⟩

/-- Condition on a downset `D` for the split of the extensions with `a` before `b` at `a`. -/
def condD (r : Fin K → Fin K → Bool) (a b : Fin K) (D : Finset (Fin K)) : Prop :=
  a ∉ D ∧ b ∉ D ∧ (∀ x ∈ D, ∀ y, r y x = true → y ∈ D) ∧ ∀ y, y ∉ D → r y a = false

theorem toL_length (σ : Equiv.Perm (Fin K)) : (toL σ).length = K := by simp [toL]

theorem toL_pos {σ : Equiv.Perm (Fin K)} {l : List (Fin K)} (h : toL σ = l) {k : ℕ}
    (hk : k < l.length) : ((σ l[k]) : ℕ) = k := by
  subst h
  simp [toL]

theorem toL_split {σ : Equiv.Perm (Fin K)} {l1 l2 : List (Fin K)} {a b : Fin K}
    (h : toL σ = l1 ++ a :: l2) (hb : b ∈ l2) : σ a < σ b := by
  have hlen : (l1 ++ a :: l2).length = l1.length + 1 + l2.length := by simp; omega
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hb
  have ha := toL_pos h (k := l1.length) (by omega)
  have hb' := toL_pos h (k := l1.length + 1 + p) (by omega)
  have e1 : (l1 ++ a :: l2)[l1.length]'(by omega) = a := by simp
  have e2 : (l1 ++ a :: l2)[l1.length + 1 + p]'(by omega) = l2[p] := by
    rw [List.getElem_append_right (by omega)]
    simp only [show l1.length + 1 + p - l1.length = p + 1 by omega, List.getElem_cons_succ]
  rw [e1] at ha
  rw [e2] at hb'
  rw [Fin.lt_def, ha, hb']
  omega

/-- **Splitting at `a`.** -/
theorem decomp_le (r : Fin K → Fin K → Bool) {a b : Fin K} (hab : a ≠ b)
    (S : Finset (Finset (Fin K))) (hS : ∀ D ∈ S, condD r a b D) :
    ∑ D ∈ S, (VL r D).card * (VL r (Dᶜ.erase a)).card ≤
      ((ExtR r).filter fun σ => σ a < σ b).card := by
  classical
  have hcard : (S.sigma fun D => VL r D ×ˢ VL r (Dᶜ.erase a)).card =
      ∑ D ∈ S, (VL r D).card * (VL r (Dᶜ.erase a)).card := by
    rw [Finset.card_sigma]
    simp [Finset.card_product]
  rw [← hcard, ← Finset.card_image_of_injective _ toL_injective]
  apply Finset.card_le_card_of_injOn (fun p => p.2.1 ++ a :: p.2.2)
  · rintro ⟨D, l1, l2⟩ hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product,
      Finset.mem_sigma] at hp
    obtain ⟨hD, h1, h2⟩ := hp
    obtain ⟨haD, hbD, hdown, hmin⟩ := hS D hD
    rw [mem_VL] at h1 h2
    obtain ⟨n1, m1, g1, i1⟩ := h1
    obtain ⟨n2, m2, g2, i2⟩ := h2
    have hm2 : ∀ x, x ∈ l2 ↔ x ≠ a ∧ x ∉ D := fun x => by
      rw [m2 x, Finset.mem_erase, Finset.mem_compl]
    have ha2 : a ∉ l2 := fun h => ((hm2 a).1 h).1 rfl
    have hnd : (l1 ++ a :: l2).Nodup := by
      rw [List.nodup_append]
      refine ⟨n1, List.nodup_cons.2 ⟨ha2, n2⟩, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hxD := (m1 x).1 hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact haD hxD
      · exact ((hm2 x).1 hy).2 hxD
    have hall : ∀ x, x ∈ l1 ++ a :: l2 := by
      intro x
      by_cases hx : x ∈ D
      · exact List.mem_append_left _ ((m1 x).2 hx)
      by_cases hxa : x = a
      · subst hxa; simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ((hm2 x).2 ⟨hxa, hx⟩))
    have hgood : Good r (l1 ++ a :: l2) := by
      refine ⟨?_, ?_⟩
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨g1, ⟨fun y hy => hmin y ((hm2 y).1 hy).2, g2⟩, ?_⟩
        intro x hx y hy
        by_contra hc
        have hyD := hdown x ((m1 x).1 hx) y (by simpa using hc)
        rcases List.mem_cons.1 hy with rfl | hy
        · exact haD hyD
        · exact ((hm2 y).1 hy).2 hyD
      · intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact i1 x h
        · rcases List.mem_cons.1 h with rfl | h
          · exact hmin _ haD
          · exact i2 x h
    obtain ⟨σ, hσ⟩ := exists_toL_eq hnd hall
    have hσE : σ ∈ ExtR r := (good_toL_iff r σ).1 (hσ ▸ hgood)
    have hb2 : b ∈ l2 := (hm2 b).2 ⟨Ne.symm hab, hbD⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨hσE, toL_split hσ hb2⟩, hσ⟩)
  · rintro ⟨D, l1, l2⟩ hp ⟨D', l1', l2'⟩ hp' heq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product] at hp hp'
    simp only at heq
    obtain ⟨hD, h1, h2⟩ := hp
    obtain ⟨hD', h1', h2'⟩ := hp'
    rw [mem_VL] at h1 h1'
    have ha1 : a ∉ l1 := fun h => (hS D hD).1 ((h1.2.1 a).1 h)
    have ha1' : a ∉ l1' := fun h => (hS D' hD').1 ((h1'.2.1 a).1 h)
    obtain ⟨e1, e2⟩ := append_cons_inj ha1 ha1' heq
    subst e1 e2
    have hDD : D = D' := by
      ext x
      rw [← h1.2.1 x, ← h1'.2.1 x]
    subst hDD
    rfl

/-- Reversing orders: valid orderings for the reversed relation reverse into valid orderings. -/
theorem card_VL_flip_le (r : Fin K → Fin K → Bool) (S : Finset (Fin K)) :
    (VL (fun x y => r y x) S).card ≤ (VL r S).card := by
  apply Finset.card_le_card_of_injOn List.reverse
  · intro l hl
    rw [Finset.mem_coe, mem_VL] at hl ⊢
    obtain ⟨n, m, g1, g2⟩ := hl
    refine ⟨List.nodup_reverse.2 n, fun x => by rw [List.mem_reverse]; exact m x, ?_, ?_⟩
    · rw [List.pairwise_reverse]; exact g1
    · intro x hx; exact g2 x (List.mem_reverse.1 hx)
  · intro l _ l' _ h
    exact List.reverse_injective h

/-! ### Part 2: bits, memos, folds -/

theorem ofNat_toNat64 {mi : ℕ} (h : mi < 2 ^ 64) : (UInt64.ofNat mi).toNat = mi := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem lt64 {K mi : ℕ} (hK : K < 64) (hmi : mi < 2 ^ K) : mi < 2 ^ 64 :=
  lt_of_lt_of_le hmi (Nat.pow_le_pow_right (by norm_num) hK.le)

theorem notIn_eq {mi x : ℕ} (hmi : mi < 2 ^ 64) (hx : x < 64) :
    notIn (UInt64.ofNat mi) x = !(mi.testBit x) := by
  have := testU (rem := UInt64.ofNat mi) hx
  rw [ofNat_toNat64 hmi] at this
  rw [← this, notIn, bne, Bool.not_not]

theorem relF_bmArr (K : ℕ) (up : Array ℕ) : relF K (bmArr K up) = fun x y => relF K up y x := by
  funext x y
  have h := testBit_belowMask K up x y
  have hb := bmArr_getD K up x
  simp only [relF, relA, row] at h ⊢
  rw [hb]
  cases hc : (belowMask K up ↑x).testBit ↑y
  · cases hr : (up.getD ↑y 0).testBit ↑x
    · rfl
    · exact absurd (h.2 ⟨y.2, hr⟩) (by simp [hc])
  · exact ((h.1 hc).2).symm

theorem subU_imp {K : ℕ} (hK : K < 64) (up : Array ℕ) {mi : ℕ} (hmi : mi < 2 ^ 64) (x : Fin K)
    (h : subU (bmArrU K up) (UInt64.ofNat mi) x.val = true) :
    ∀ y : Fin K, relF K up y x = true → mi.testBit y = true := by
  intro y hy
  simp only [subU, beq_iff_eq] at h
  have h2 := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, bmArrU, getD_mapU, UInt64.toNat_ofNat', ofNat_toNat64 hmi,
    Nat.mod_eq_of_lt (bmArr_lt K hK up x)] at h2
  have hb : ((bmArr K up).getD x 0).testBit y = true := by
    rw [bmArr_getD]
    exact (testBit_belowMask K up x y).2 ⟨y.2, hy⟩
  have := congrArg (fun n => n.testBit y) h2
  simp only [Nat.testBit_land, hb, Bool.true_and] at this
  exact this

theorem dsU_imp {K : ℕ} (hK : K < 64) (up : Array ℕ) {mi : ℕ} (hmi : mi < 2 ^ 64)
    (h : dsU K (bmArrU K up) (UInt64.ofNat mi) = true) :
    ∀ x : Fin K, mi.testBit x = true → ∀ y : Fin K, relF K up y x = true → mi.testBit y = true := by
  intro x hx
  simp only [dsU, List.all_eq_true, Bool.or_eq_true] at h
  rcases h x (List.mem_finRange x) with h1 | h1
  · rw [notIn_eq hmi (lt_trans x.2 hK), hx] at h1; simp at h1
  · exact subU_imp hK up hmi x h1

theorem fullU_toNat {K : ℕ} (hK : K < 64) : (fullU K).toNat = 2 ^ K - 1 := by
  rw [fullU, ofNat_toNat64]
  have : 2 ^ K ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hK.le
  omega

theorem maskSet_u {K : ℕ} (hK : K < 64) {mi : ℕ} (hmi : mi < 2 ^ K) (a : Fin K)
    (ha : mi.testBit a = false) :
    maskSet K ((fullU K ^^^ UInt64.ofNat mi) ^^^ bitU a.val).toNat = (maskSet K mi)ᶜ.erase a := by
  rw [UInt64.toNat_xor, UInt64.toNat_xor, fullU_toNat hK, ofNat_toNat64 (lt64 hK hmi),
    bitU_toNat (lt_trans a.2 hK)]
  ext x
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_compl, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, x.2,
    decide_true]
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · have : (a : ℕ) ≠ x := fun h => hxa (Fin.ext h.symm)
    simp [hxa, this]

theorem memo_spec {K : ℕ} (hK : K < 64) (up : Array ℕ) :
    MemoA K up (cntU K (bmArrU K up) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)).2 := by
  have hK0 : 0 < 2 ^ K := pow_pos (by norm_num) K
  rw [bmArrU, cntU_eq K hK _ (bmArr_lt K hK up), fullU_toNat hK]
  exact (cntA_spec K up K (2 ^ K - 1) _ (by omega) (by rw [maskSet_full]; simp) (fun k hk => by
    exfalso; apply hk
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl)).2

theorem apG_le {K : ℕ} {up : Array ℕ} {mG : Array ℕ} (h : MemoA K up mG) (k : ℕ) :
    apG mG k ≤ cS K up k := by
  unfold apG
  split_ifs with h0
  · subst h0; rw [cS_zero]
  · by_cases hz : mG.getD k 0 = 0
    · rw [hz]; exact Nat.zero_le _
    · rw [h k hz]; omega

theorem apF_le {K : ℕ} {up : Array ℕ} {mF : Array ℕ} (h : MemoA K (bmArr K up) mF) (k : ℕ) :
    apF mF k ≤ cS K up k := by
  have h1 : apF mF k ≤ cS K (bmArr K up) k := apG_le h k
  have h2 : cS K (bmArr K up) k ≤ cS K up k := by
    unfold cS
    rw [relF_bmArr]
    exact card_VL_flip_le _ _
  omega

theorem getD_modify (N : Array ℕ) (k idx : ℕ) (f : ℕ → ℕ) (hk : k < N.size) :
    (N.modify k f).getD idx 0 = if k = idx then f (N.getD k 0) else N.getD idx 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split_ifs with h
  · subst h; simp [Array.getElem?_eq_getElem hk]
  · rfl

/-- Folds that add a fixed amount at index `idx` and keep the size. -/
theorem foldl_add {α : Type*} (g : Array ℕ → α → Array ℕ) (idx n : ℕ) (c : α → ℕ)
    (hsize : ∀ N x, N.size = n → (g N x).size = n)
    (hval : ∀ N x, N.size = n → (g N x).getD idx 0 = N.getD idx 0 + c x) :
    ∀ (L : List α) (N : Array ℕ), N.size = n →
      (L.foldl g N).getD idx 0 = N.getD idx 0 + (L.map c).sum ∧ (L.foldl g N).size = n
  | [], N, hN => by simp [hN]
  | x :: L, N, hN => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := foldl_add g idx n c hsize hval L (g N x) (hsize N x hN)
      refine ⟨?_, h2⟩
      rw [h1, hval N x hN, List.map_cons, List.sum_cons]
      ring

theorem foldl_size {α : Type*} (g : Array ℕ → α → Array ℕ) (n : ℕ)
    (hsize : ∀ N x, N.size = n → (g N x).size = n) :
    ∀ (L : List α) (N : Array ℕ), N.size = n → (L.foldl g N).size = n
  | [], N, hN => hN
  | x :: L, N, hN => by rw [List.foldl_cons]; exact foldl_size g n hsize L _ (hsize N x hN)

theorem idx_inj {K a b i j : ℕ} (ha : a < K) (hb : b < K) (hi : i < K) (hj : j < K) :
    a * K + b = i * K + j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    have hK : 0 < K := by omega
    have d1 : (a * K + b) / K = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb, zero_add]
    have d2 : (i * K + j) / K = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add]
    have hai : a = i := by rw [← d1, ← d2, h]
    subst hai
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem idx_lt {K a b : ℕ} (ha : a < K) (hb : b < K) : a * K + b < K * K := by
  have : a * K + b < (a + 1) * K := by rw [Nat.add_mul, one_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right K ha)

theorem addB_size (K : ℕ) (m : UInt64) (a w : ℕ) (N : Array ℕ) :
    (addB K m a w N).size = N.size := by
  unfold addB
  exact foldl_size _ N.size (fun N' x h => by split_ifs <;> simp only [Array.size_modify, h]) _ N rfl

theorem addB_val (K : ℕ) (m : UInt64) {a : ℕ} (ha : a < K) (w : ℕ) (N : Array ℕ)
    (hN : N.size = K * K) {i j : ℕ} (hi : i < K) (hj : j < K) :
    (addB K m a w N).getD (i * K + j) 0 =
      N.getD (i * K + j) 0 + if i = a ∧ notIn m j = true ∧ j ≠ a then w else 0 := by
  unfold addB
  have := (foldl_add (fun N (b : Fin K) => if notIn m b.val && b.val != a then
      N.modify (a * K + b.val) (· + w) else N) (i * K + j) (K * K)
    (fun b => if notIn m b.val = true ∧ b.val ≠ a ∧ a * K + b.val = i * K + j then w else 0)
    (fun N x h => by split_ifs <;> simp only [Array.size_modify, h])
    (fun N x h => by
      split_ifs with h1 h2 h2
      · rw [getD_modify _ _ _ _ (by rw [h]; exact idx_lt ha x.2), if_pos h2.2.2, h2.2.2]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        rw [getD_modify _ _ _ _ (by rw [h]; exact idx_lt ha x.2), if_neg (fun h3 => h2 ⟨h1.1, h1.2, h3⟩)]
        simp
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at h1
        exact absurd (h1 h2.1) (by simpa using h2.2.1)
      · simp)
    (List.finRange K) N hN).1
  rw [this, ← Fin.sum_univ_def]
  congr 1
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp only
    by_cases h : i = a ∧ notIn m j = true ∧ j ≠ a
    · obtain ⟨rfl, h2, h3⟩ := h
      simp [h2, h3]
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      exact h ⟨((idx_inj ha hj hi hj).1 h3).1.symm, h1, h2⟩
  · intro b _ hb
    rw [if_neg]
    rintro ⟨_, _, h3⟩
    exact hb (Fin.ext ((idx_inj ha b.2 hi hj).1 h3).2)
  · simp

theorem addA_size (K : ℕ) (bm : Array UInt64) (mG : Array ℕ) (full m : UInt64) (f : ℕ)
    (N : Array ℕ) : (addA K bm mG full m f N).size = N.size := by
  unfold addA
  exact foldl_size _ N.size (fun N' x h => by split_ifs <;> simp only [addB_size, h]) _ N rfl

theorem addA_val (K : ℕ) (bm : Array UInt64) (mG : Array ℕ) (full m : UInt64) (f : ℕ)
    (N : Array ℕ) (hN : N.size = K * K) {i j : ℕ} (hi : i < K) (hj : j < K) :
    (addA K bm mG full m f N).getD (i * K + j) 0 = N.getD (i * K + j) 0 +
      if notIn m i = true ∧ subU bm m i = true ∧ notIn m j = true ∧ j ≠ i then
        f * apG mG ((full ^^^ m) ^^^ bitU i).toNat else 0 := by
  unfold addA
  have := (foldl_add (fun N (a : Fin K) => if notIn m a.val && subU bm m a.val then
      addB K m a.val (f * apG mG ((full ^^^ m) ^^^ bitU a.val).toNat) N else N) (i * K + j) (K * K)
    (fun a => if notIn m a.val = true ∧ subU bm m a.val = true then
      (if i = a.val ∧ notIn m j = true ∧ j ≠ a.val then
        f * apG mG ((full ^^^ m) ^^^ bitU a.val).toNat else 0) else 0)
    (fun N x h => by split_ifs <;> simp only [addB_size, h])
    (fun N x h => by
      by_cases h1 : notIn m x.val = true ∧ subU bm m x.val = true
      · rw [if_pos (by simp [h1]), if_pos h1]
        exact addB_val K m x.2 _ N h hi hj
      · rw [if_neg (by simpa using h1), if_neg h1]
        simp)
    (List.finRange K) N hN).1
  rw [this, ← Fin.sum_univ_def]
  congr 1
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp only [Fin.val_mk]
    by_cases h : notIn m i = true ∧ subU bm m i = true
    · by_cases h' : notIn m j = true ∧ j ≠ i
      · simp [h, h']
      · have : ¬ (notIn m i = true ∧ subU bm m i = true ∧ notIn m j = true ∧ j ≠ i) :=
          fun h3 => h' ⟨h3.2.2.1, h3.2.2.2⟩
        rw [if_pos h, if_neg (fun h3 => h' h3.2), if_neg this]
    · have : ¬ (notIn m i = true ∧ subU bm m i = true ∧ notIn m j = true ∧ j ≠ i) :=
        fun h3 => h ⟨h3.1, h3.2.1⟩
      rw [if_neg h, if_neg this]
  · intro a _ ha
    split_ifs with h1 h2
    · exact absurd (Fin.ext h2.1.symm) ha
    · rfl
    · rfl
  · simp

/-- The term of mask `mi` at pair `(i, j)` (as computed). -/
def termM (K : ℕ) (bm : Array UInt64) (mG mF : Array ℕ) (full : UInt64) (i j mi : ℕ) : ℕ :=
  if apF mF mi ≠ 0 ∧ dsU K bm (UInt64.ofNat mi) = true then
    (if notIn (UInt64.ofNat mi) i = true ∧ subU bm (UInt64.ofNat mi) i = true ∧
        notIn (UInt64.ofNat mi) j = true ∧ j ≠ i then
      apF mF mi * apG mG ((full ^^^ UInt64.ofNat mi) ^^^ bitU i).toNat else 0)
  else 0

theorem pairTab_val (K : ℕ) (up : Array ℕ) {i j : ℕ} (hi : i < K) (hj : j < K) :
    (pairTab K up).2.getD (i * K + j) 0 =
      ((List.range (2 ^ K)).map (termM K (bmArrU K up)
        (cntU K (bmArrU K up) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)).2
        (cntU K (bmArrU K (bmArr K up)) (List.finRange K) K (fullU K)
          (Array.replicate (2 ^ K) 0)).2 (fullU K) i j)).sum := by
  unfold pairTab
  simp only
  set mG := (cntU K (bmArrU K up) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)).2
  set mF := (cntU K (bmArrU K (bmArr K up)) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)).2
  have := (foldl_add (addM K (bmArrU K up) mG mF (fullU K)) (i * K + j) (K * K)
    (termM K (bmArrU K up) mG mF (fullU K) i j)
    (fun N x h => by
      unfold addM; simp only
      split_ifs <;> simp only [addA_size, h])
    (fun N x h => by
      unfold addM termM; simp only
      by_cases h1 : apF mF x = 0
      · rw [if_pos h1, if_neg (fun h2 => h2.1 h1)]; simp
      · rw [if_neg h1]
        by_cases h2 : dsU K (bmArrU K up) (UInt64.ofNat x) = true
        · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          exact addA_val K _ _ _ _ _ N h hi hj
        · rw [if_neg h2, if_neg (fun h3 => h2 h3.2)]; simp)
    (List.range (2 ^ K)) (Array.replicate (K * K) 0) (by simp)).1
  rw [this]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, idx_lt hi hj]

/-! ### Part 3: the bound, and soundness of the all-pairs checks -/

theorem mem_maskSet {K m : ℕ} {x : Fin K} : x ∈ maskSet K m ↔ m.testBit x = true := by
  simp [maskSet]

theorem maskSet_injOn (K : ℕ) : Set.InjOn (maskSet K) (Finset.range (2 ^ K) : Set ℕ) := by
  intro m hm m' hm' h
  simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < K
  · have := congrArg (fun S => (⟨i, hi⟩ : Fin K) ∈ S) h
    simp only [mem_maskSet, eq_iff_iff] at this
    cases h1 : m.testBit i <;> cases h2 : m'.testBit i <;> simp_all
  · have h2 : 2 ^ K ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem list_range_sum (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.sum_range_succ, Finset.sum_range_succ, list_range_sum f n]

/-- The true term of a mask. -/
noncomputable def termT (K : ℕ) (up : Array ℕ) (i j : Fin K) (D : Finset (Fin K)) : ℕ := by
  classical
  exact if condD (relF K up) i j D then
    (VL (relF K up) D).card * (VL (relF K up) (Dᶜ.erase i)).card else 0

theorem termM_le {K : ℕ} (hK : K < 64) (up : Array ℕ) (i j : Fin K) {mi : ℕ} (hmi : mi < 2 ^ K) :
    termM K (bmArrU K up)
        (cntU K (bmArrU K up) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)).2
        (cntU K (bmArrU K (bmArr K up)) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)).2
        (fullU K) i j mi ≤ termT K up i j (maskSet K mi) := by
  classical
  have h64 := lt64 hK hmi
  unfold termM
  split_ifs with h1 h2
  · obtain ⟨hf, hds⟩ := h1
    obtain ⟨hni, hsi, hnj, hji⟩ := h2
    rw [notIn_eq h64 (lt_trans i.2 hK)] at hni
    rw [notIn_eq h64 (lt_trans j.2 hK)] at hnj
    have hiD : i ∉ maskSet K mi := by rw [mem_maskSet]; simpa using hni
    have hjD : j ∉ maskSet K mi := by rw [mem_maskSet]; simpa using hnj
    have hcond : condD (relF K up) i j (maskSet K mi) := by
      refine ⟨hiD, hjD, ?_, ?_⟩
      · intro x hx y hy
        rw [mem_maskSet] at hx ⊢
        exact dsU_imp hK up h64 hds x hx y hy
      · intro y hy
        by_contra hc
        apply hy
        rw [mem_maskSet]
        exact subU_imp hK up h64 i hsi y (by simpa using hc)
    unfold termT
    rw [if_pos hcond]
    have hF := apF_le (memo_spec hK (bmArr K up)) mi
    have hG := apG_le (memo_spec hK up) ((fullU K ^^^ UInt64.ofNat mi) ^^^ bitU i.val).toNat
    have hi' : mi.testBit i = false := by simpa using hni
    rw [cS, maskSet_u hK hmi i hi'] at hG
    rw [cS] at hF
    exact Nat.mul_le_mul hF hG
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **Every table value is at most the true number of extensions with `i` before `j`.** -/
theorem pairTab_le {K : ℕ} (hK : K < 64) (up : Array ℕ) {i j : Fin K} (hij : i ≠ j) :
    (pairTab K up).2.getD (i * K + j) 0 ≤ ((extA K up).filter fun σ => σ i < σ j).card := by
  classical
  rw [pairTab_val K up i.2 j.2, list_range_sum]
  calc _ ≤ ∑ mi ∈ Finset.range (2 ^ K), termT K up i j (maskSet K mi) :=
        Finset.sum_le_sum fun mi hmi => termM_le hK up i j (Finset.mem_range.1 hmi)
    _ = ∑ D ∈ (Finset.range (2 ^ K)).image (maskSet K), termT K up i j D :=
        (Finset.sum_image (maskSet_injOn K)).symm
    _ = ∑ D ∈ ((Finset.range (2 ^ K)).image (maskSet K)).filter (condD (relF K up) i j),
          (VL (relF K up) D).card * (VL (relF K up) (Dᶜ.erase i)).card := by
        rw [Finset.sum_filter]
        rfl
    _ ≤ _ := decomp_le _ hij _ fun D hD => (Finset.mem_filter.1 hD).2

theorem pairTab_fst (K : ℕ) (up : Array ℕ) : (pairTab K up).1 = countU K up := rfl

theorem nItemOKA_imp {K : ℕ} (hK : K < 64) {up : Array ℕ} (hs : up.size = K)
    {look : ℕ → ℕ × Array ℕ} {sz t : ℕ} (it : NItem)
    (h : nItemOKA K look sz t up (pairTab K up).1 (pairTab K up).2 it = true) :
    nItemOKL K look sz t up (countA K up) it = true := by
  cases it with
  | ref a b d c perm => simpa only [nItemOKA, nItemOKL] using h
  | cnt a b =>
    simp only [nItemOKA, nItemOKL, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, hab⟩, hc⟩ := h
    refine ⟨⟨⟨ha, hb⟩, hab⟩, ?_⟩
    have hab' : (⟨a, ha⟩ : Fin K) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
    have c1 := countA_eq_card K (closureAdd K up a b)
    rw [(closureAdd_spec up ⟨a, ha⟩ ⟨b, hb⟩ hs).2] at c1
    have c0 := countA_eq_card K up
    have hsplit := card_split (extA K up) hab'
    have n1 := pairTab_le hK up hab'
    have n2 := pairTab_le hK up (Ne.symm hab')
    simp only at n1 n2
    rw [pairTab_fst, countU_eq_countA hK] at hc
    rcases hc with hc | hc <;> omega

theorem nEntOKA_imp {K : ℕ} (hK : K < 64) {look : ℕ → ℕ × Array ℕ} {sz : ℕ} {en : NEnt}
    (h : nEntOKA K look sz en = true) : nEntOKL K look sz en = true := by
  unfold nEntOKA at h
  unfold nEntOKL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨hs, hrest⟩ := h
  refine ⟨hs, ?_⟩
  split_ifs at hrest ⊢ with hE
  · rwa [countU_eq_countA hK] at hrest
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrest ⊢
    obtain ⟨⟨ht, hcov⟩, hall⟩ := hrest
    exact ⟨⟨ht, hcov⟩, fun it hit => nItemOKA_imp hK hs it (hall it hit)⟩

theorem partLineOKPA_imp {K : ℕ} (hK : K < 64) {look : ℕ → ℕ × Array ℕ} {sz : ℕ}
    {parse : String → Option NEnt} {l : String} {i : ℕ}
    (h : partLineOKPA K look sz parse l i = true) : partLineOKP K look sz parse l i = true := by
  unfold partLineOKPA at h
  unfold partLineOKP
  cases hp : parse l with
  | none => rw [hp] at h; exact h
  | some e =>
    rw [hp] at h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, nEntOKA_imp hK h.2⟩

theorem partOKPA_imp {K : ℕ} (hK : K < 64) {look : ℕ → ℕ × Array ℕ} {sz : ℕ}
    {parse : String → Option NEnt} {s : String} {off len : ℕ}
    (h : partOKPA K look sz parse s off len = true) : partOKP K look sz parse s off len = true := by
  unfold partOKPA at h
  unfold partOKP
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun p hp => partLineOKPA_imp hK (h.2 p hp)⟩

theorem topPartOKA_imp {K : ℕ} (hK : K < 64) {look : ℕ → ℕ × Array ℕ} {sz : ℕ}
    {xs : List (ℕ × ℕ × Array ℕ)} {s : String} {off len : ℕ}
    (h : topPartOKA K look sz xs s off len = true) : topPartOK K look sz xs s off len = true := by
  unfold topPartOKA at h
  unfold topPartOK
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun p hp => ?_⟩
  have h2 := h.2 p hp
  unfold topLineOKA at h2
  unfold topLineOK
  cases hx : parseXLine p.1 with
  | none => rw [hx] at h2; exact partLineOKPA_imp hK h2
  | some x => rw [hx] at h2; exact h2

/-- `shard_sound` with the all-pairs counter. -/
theorem shard_soundA {K t N : ℕ} (hK : K < 64) {Q : Array ℕ} {look : ℕ → ℕ × Array ℕ}
    {parse : String → Option NEnt} (hhead : shardHeadOK t Q look N = true)
    (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, partOKPA K look N parse s p.1 p.2 = true) :
    ¬ canReach (extA K Q) t :=
  shard_sound hhead ps hchain fun p hp => by
    obtain ⟨s, hs⟩ := hparts p hp
    exact ⟨s, partOKPA_imp hK hs⟩

/-- `gNR_lt_of_top` with the all-pairs counter. -/
theorem gNR_lt_of_topA {K T N : ℕ} (hK : K < 64) {look : ℕ → ℕ × Array ℕ}
    {xs : List (ℕ × ℕ × Array ℕ)} (hhead : splitHeadOK K T look N = true)
    (hxs : ∀ x ∈ xs, ¬ canReach (extA K x.2.2) x.2.1)
    (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, topPartOKA K look N xs s p.1 p.2 = true) : gNR K < T :=
  gNR_lt_of_top hhead hxs ps hchain fun p hp => by
    obtain ⟨s, hs⟩ := hparts p hp
    exact ⟨s, topPartOKA_imp hK hs⟩

end NoisyTournament.LB.G17

end
