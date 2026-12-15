module

public import G17M.Poset

/-! Module copy (namespace `...G17`) of `MM33LB/GCert/Count.lean` for the sharded g(17) certificate. -/

/-!
# Counting linear extensions by a subset DP, proved correct (`count_eq_card`)

`dpArr K up` fills a table over all masks `m < 2^K`:
`D[0] = 1`, `D[m] = Σ_{x ∈ m, x minimal in m} D[m \ {x}]`; `count K up = D[2^K - 1]`.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

theorem testBit_belowMask (K : ℕ) (up : Array Nat) (x t : ℕ) :
    (belowMask K up x).testBit t = true ↔ t < K ∧ relA up t x = true := by
  unfold belowMask
  rw [testBit_foldl_or (fun i => relA up i x) (fun i => i) t (List.range K) 0]
  simp only [Nat.zero_testBit, Bool.false_eq_true, List.mem_range, false_or]
  constructor
  · rintro ⟨j, hj, h, rfl⟩; exact ⟨hj, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨t, h1, h2, rfl⟩

/-- Elements of `Fin K` in mask `m`. -/
def maskSet (K m : ℕ) : Finset (Fin K) := univ.filter fun x => m.testBit x

/-- Specification of the table entries. -/
def cS (K : ℕ) (up : Array Nat) (m : ℕ) : ℕ := (VL (relF K up) (maskSet K m)).card

theorem bmArr_getD (K : ℕ) (up : Array Nat) (x : Fin K) :
    (bmArr K up).getD x 0 = belowMask K up x := by
  simp [bmArr, Array.getD_eq_getD_getElem?, x.2]

theorem minimal_iff (K : ℕ) (up : Array Nat) (m : ℕ) (x : Fin K) :
    (∀ y ∈ maskSet K m, relF K up y x = false) ↔ (belowMask K up x &&& m) = 0 := by
  constructor
  · intro h
    apply Nat.zero_of_testBit_eq_false
    intro t
    rw [Nat.testBit_and]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨ht, hr⟩ := (testBit_belowMask K up x t).1 h1
    have := h ⟨t, ht⟩ (by simp [maskSet, h2])
    simp [relF, hr] at this
  · intro h y hy
    have hy' : m.testBit y = true := by simpa [maskSet] using hy
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    have h1 : (belowMask K up x).testBit y = true :=
      (testBit_belowMask K up x y).2 ⟨y.2, hc⟩
    have : (belowMask K up x &&& m).testBit y = true := by rw [Nat.testBit_and, h1, hy']; rfl
    rw [h, Nat.zero_testBit] at this
    exact absurd this (by simp)

theorem maskSet_xor (K m : ℕ) (x : Fin K) (hx : m.testBit x = true) :
    maskSet K (m ^^^ 2 ^ (x : ℕ)) = (maskSet K m).erase x := by
  ext y
  simp only [maskSet, mem_filter, mem_univ, true_and, mem_erase, Nat.testBit_xor,
    Nat.testBit_two_pow]
  by_cases hyx : y = x
  · subst hyx; simp [hx]
  · have : ¬ ((x : ℕ) = y) := fun h => hyx (Fin.ext h.symm)
    simp [this, hyx]

theorem xor_lt (m x : ℕ) (hx : m.testBit x = true) : m ^^^ 2 ^ x < m := by
  apply Nat.lt_of_testBit x
  · simp [Nat.testBit_xor, Nat.testBit_two_pow_self, hx]
  · exact hx
  · intro j hj
    simp [Nat.testBit_xor, Nat.testBit_two_pow, Nat.ne_of_lt hj]

theorem maskSet_zero (K : ℕ) : maskSet K 0 = ∅ := by
  ext x; simp [maskSet]

theorem maskSet_ne_empty (K m : ℕ) (hm : m < 2 ^ K) (h0 : m ≠ 0) : maskSet K m ≠ ∅ := by
  intro h
  apply h0
  apply Nat.zero_of_testBit_eq_false
  intro t
  by_cases ht : t < K
  · have : (⟨t, ht⟩ : Fin K) ∉ maskSet K m := by rw [h]; simp
    simpa [maskSet] using this
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num)
      (not_lt.1 ht)))

theorem maskSet_full (K : ℕ) : maskSet K (2 ^ K - 1) = univ := by
  ext x; simp [maskSet, Nat.testBit_two_pow_sub_one, x.2]

theorem dpStep_eq (K : ℕ) (up : Array Nat) (arr : Array Nat) (m : ℕ) (hm : m < 2 ^ K)
    (harr : ∀ k < m, arr.getD k 0 = cS K up k) : dpStep K (bmArr K up) arr m = cS K up m := by
  unfold dpStep
  split_ifs with h0
  · subst h0; simp [cS, maskSet_zero, card_VL]
  · rw [← Fin.sum_univ_def, cS, card_VL, if_neg (maskSet_ne_empty K m hm h0), maskSet, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : m.testBit x = true
    · rw [if_pos hx, bmArr_getD]
      have hmin := minimal_iff K up m x
      simp only [maskSet] at hmin
      by_cases hb : (belowMask K up x &&& m) = 0
      · rw [if_pos (by simp [hx, hb]), if_pos (hmin.2 hb), harr _ (xor_lt m x hx), cS,
          maskSet_xor K m x hx, maskSet]
      · rw [if_neg (by simp [hb]), if_neg (fun h => hb (hmin.1 h))]
    · rw [if_neg (by simp [hx]), if_neg hx]

theorem getD_push (a : Array Nat) (v k : ℕ) :
    (a.push v).getD k 0 = if k < a.size then a.getD k 0 else if k = a.size then v else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> first | rfl | omega | (rw [Array.getElem?_eq_none (by omega)]; simp) | simp

theorem dpArr_aux (K : ℕ) (up : Array Nat) : ∀ n, n ≤ 2 ^ K →
    ((List.range n).foldl (fun arr m => arr.push (dpStep K (bmArr K up) arr m)) #[]).size = n ∧
    ∀ k < n, ((List.range n).foldl (fun arr m => arr.push (dpStep K (bmArr K up) arr m)) #[]).getD k 0
      = cS K up k
  | 0, _ => by simp
  | n + 1, hn => by
      obtain ⟨h1, h2⟩ := dpArr_aux K up n (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Array.size_push]
      refine ⟨by rw [h1], fun k hk => ?_⟩
      rw [getD_push, h1]
      split_ifs with hk1 hk2
      · exact h2 k hk1
      · subst hk2; exact dpStep_eq K up _ k (by omega) h2
      · omega

theorem count_eq_card (K : ℕ) (up : Array Nat) : count K up = (extA K up).card := by
  have hK : 0 < 2 ^ K := pow_pos (by norm_num) K
  have := (dpArr_aux K up (2 ^ K) le_rfl).2 (2 ^ K - 1) (by omega)
  rw [count, dpArr, this, cS, maskSet_full, extA, card_ExtR]

/-! ### The memoized counter -/

theorem cS_zero (K : ℕ) (up : Array Nat) : cS K up 0 = 1 := by
  simp [cS, maskSet_zero, card_VL]

theorem cS_rec (K : ℕ) (up : Array Nat) (m : ℕ) (hm : m < 2 ^ K) (h0 : m ≠ 0) :
    cS K up m = ∑ x : Fin K,
      if m.testBit x && (belowMask K up x &&& m == 0) then cS K up (m ^^^ 2 ^ (x : ℕ)) else 0 := by
  rw [cS, card_VL, if_neg (maskSet_ne_empty K m hm h0), maskSet, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : m.testBit x = true
  · rw [if_pos hx]
    have hmin := minimal_iff K up m x
    simp only [maskSet] at hmin
    by_cases hb : (belowMask K up x &&& m) = 0
    · rw [if_pos (hmin.2 hb), if_pos (by simp [hx, hb]), cS, maskSet_xor K m x hx, maskSet]
    · rw [if_neg (fun h => hb (hmin.1 h)), if_neg (by simp [hb])]
  · rw [if_neg hx, if_neg (by simp [hx])]

/-- All memo entries are correct. -/
def MemoOK (K : ℕ) (up : Array Nat) (memo : Std.HashMap Nat Nat) : Prop :=
  ∀ k v, memo[k]? = some v → v = cS K up k

theorem card_maskSet_xor (K m : ℕ) (x : Fin K) (hx : m.testBit x = true) :
    (maskSet K (m ^^^ 2 ^ (x : ℕ))).card + 1 = (maskSet K m).card := by
  rw [maskSet_xor K m x hx]
  exact Finset.card_erase_add_one (by simp [maskSet, hx])

theorem cntM_spec (K : ℕ) (up : Array Nat) : ∀ (fuel rem : ℕ) (memo : Std.HashMap Nat Nat),
    rem < 2 ^ K → (maskSet K rem).card ≤ fuel → MemoOK K up memo →
      (cntM K (bmArr K up) fuel rem memo).1 = cS K up rem ∧
        MemoOK K up (cntM K (bmArr K up) fuel rem memo).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem memo hrem hcard hmemo
    have h0 : rem = 0 := by
      by_contra h
      have := maskSet_ne_empty K rem hrem h
      have : (maskSet K rem).card = 0 := by omega
      exact (maskSet_ne_empty K rem hrem h) (Finset.card_eq_zero.1 this)
    subst h0
    simp [cntM, cS_zero, hmemo]
  | succ fuel ih =>
    intro rem memo hrem hcard hmemo
    by_cases h0 : rem = 0
    · subst h0; simp [cntM, cS_zero, hmemo]
    · simp only [cntM, if_neg h0]
      cases hlook : memo[rem]? with
      | some v => exact ⟨hmemo rem v hlook, hmemo⟩
      | none =>
        simp only
        -- the fold over the candidate elements
        have fold : ∀ (L : List (Fin K)) (acc : ℕ × Std.HashMap Nat Nat), MemoOK K up acc.2 →
            (L.foldl (fun (acc : Nat × Std.HashMap Nat Nat) (x : Fin K) =>
              if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
                ((acc.1 + (cntM K (bmArr K up) fuel (rem ^^^ 2 ^ x.val) acc.2).1),
                  (cntM K (bmArr K up) fuel (rem ^^^ 2 ^ x.val) acc.2).2)
              else acc) acc).1 = acc.1 + (L.map fun x : Fin K =>
                if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
                  cS K up (rem ^^^ 2 ^ x.val) else 0).sum ∧
            MemoOK K up (L.foldl (fun (acc : Nat × Std.HashMap Nat Nat) (x : Fin K) =>
              if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
                ((acc.1 + (cntM K (bmArr K up) fuel (rem ^^^ 2 ^ x.val) acc.2).1),
                  (cntM K (bmArr K up) fuel (rem ^^^ 2 ^ x.val) acc.2).2)
              else acc) acc).2 := by
          intro L
          induction L with
          | nil => intro acc h; simp [h]
          | cons x L ihL =>
            intro acc hacc
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            by_cases hc : (rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0)) = true
            · rw [if_pos hc, if_pos hc]
              have hx : rem.testBit x = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
              have hlt : rem ^^^ 2 ^ (x : ℕ) < 2 ^ K :=
                Nat.xor_lt_two_pow hrem (Nat.pow_lt_pow_right (by norm_num) x.2)
              have hc2 := card_maskSet_xor K rem x hx
              obtain ⟨e1, e2⟩ := ih (rem ^^^ 2 ^ (x : ℕ)) acc.2 hlt (by omega) hacc
              obtain ⟨f1, f2⟩ := ihL (acc.1 + (cntM K (bmArr K up) fuel (rem ^^^ 2 ^ x.val) acc.2).1,
                (cntM K (bmArr K up) fuel (rem ^^^ 2 ^ x.val) acc.2).2) e2
              refine ⟨?_, f2⟩
              rw [f1]; simp only [e1]; ring
            · rw [if_neg hc, if_neg hc]
              obtain ⟨f1, f2⟩ := ihL acc hacc
              exact ⟨by rw [f1]; ring, f2⟩
        obtain ⟨r1, r2⟩ := fold (List.finRange K) (0, memo) hmemo
        have hS : ((List.finRange K).map fun x : Fin K =>
            if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
              cS K up (rem ^^^ 2 ^ x.val) else 0).sum = cS K up rem := by
          rw [← Fin.sum_univ_def, cS_rec K up rem hrem h0]
          refine sum_congr rfl fun x _ => ?_
          rw [bmArr_getD]
        refine ⟨?_, ?_⟩
        · rw [r1, zero_add, hS]
        · intro k v hk
          rw [Std.HashMap.getElem?_insert] at hk
          split_ifs at hk with hkr
          · simp only [beq_iff_eq] at hkr
            subst hkr
            simp only [Option.some.injEq] at hk
            rw [← hk, r1, zero_add, hS]
          · exact r2 k v hk

theorem countM_eq_card (K : ℕ) (up : Array Nat) : countM K up = (extA K up).card := by
  have hK : 0 < 2 ^ K := pow_pos (by norm_num) K
  have h := (cntM_spec K up K (2 ^ K - 1) {} (by omega)
    (by rw [maskSet_full]; simp) (fun k v hk => by simp at hk)).1
  rw [countM, h, cS, maskSet_full, extA, card_ExtR]

/-! ### The array-memoized counter (used by the checkers) -/

/-- All nonzero memo entries are correct (`value + 1`). -/
def MemoA (K : ℕ) (up : Array Nat) (memo : Array Nat) : Prop :=
  ∀ k, memo.getD k 0 ≠ 0 → memo.getD k 0 = cS K up k + 1

theorem getD_set! (a : Array Nat) (i v j : ℕ) :
    (a.set! i v).getD j 0 = if i = j ∧ i < a.size then v else a.getD j 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < a.size
    · simp [h2]
    · simp [h2, Array.getElem?_eq_none (show a.size ≤ i by omega)]
  · simp [h1]

theorem cntA_spec (K : ℕ) (up : Array Nat) : ∀ (fuel rem : ℕ) (memo : Array Nat),
    rem < 2 ^ K → (maskSet K rem).card ≤ fuel → MemoA K up memo →
      (cntA K (bmArr K up) (List.finRange K) fuel rem memo).1 = cS K up rem ∧
        MemoA K up (cntA K (bmArr K up) (List.finRange K) fuel rem memo).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem memo hrem hcard hmemo
    have h0 : rem = 0 := by
      by_contra h
      have : (maskSet K rem).card = 0 := by omega
      exact (maskSet_ne_empty K rem hrem h) (Finset.card_eq_zero.1 this)
    subst h0
    simp [cntA, cS_zero, hmemo]
  | succ fuel ih =>
    intro rem memo hrem hcard hmemo
    by_cases h0 : rem = 0
    · subst h0; simp [cntA, cS_zero, hmemo]
    · simp only [cntA, if_neg h0]
      by_cases hlook : memo.getD rem 0 ≠ 0
      · rw [if_pos hlook]
        refine ⟨?_, hmemo⟩
        have := hmemo rem hlook
        simp only [this, Nat.add_sub_cancel]
      · rw [if_neg hlook]
        simp only
        have fold : ∀ (L : List (Fin K)) (acc : ℕ × Array Nat), MemoA K up acc.2 →
            (L.foldl (fun (acc : Nat × Array Nat) (x : Fin K) =>
              if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
                ((acc.1 + (cntA K (bmArr K up) (List.finRange K) fuel (rem ^^^ 2 ^ x.val) acc.2).1),
                  (cntA K (bmArr K up) (List.finRange K) fuel (rem ^^^ 2 ^ x.val) acc.2).2)
              else acc) acc).1 = acc.1 + (L.map fun x : Fin K =>
                if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
                  cS K up (rem ^^^ 2 ^ x.val) else 0).sum ∧
            MemoA K up (L.foldl (fun (acc : Nat × Array Nat) (x : Fin K) =>
              if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
                ((acc.1 + (cntA K (bmArr K up) (List.finRange K) fuel (rem ^^^ 2 ^ x.val) acc.2).1),
                  (cntA K (bmArr K up) (List.finRange K) fuel (rem ^^^ 2 ^ x.val) acc.2).2)
              else acc) acc).2 := by
          intro L
          induction L with
          | nil => intro acc h; simp [h]
          | cons x L ihL =>
            intro acc hacc
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            by_cases hc : (rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0)) = true
            · rw [if_pos hc, if_pos hc]
              have hx : rem.testBit x = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
              have hlt : rem ^^^ 2 ^ (x : ℕ) < 2 ^ K :=
                Nat.xor_lt_two_pow hrem (Nat.pow_lt_pow_right (by norm_num) x.2)
              have hc2 := card_maskSet_xor K rem x hx
              obtain ⟨e1, e2⟩ := ih (rem ^^^ 2 ^ (x : ℕ)) acc.2 hlt (by omega) hacc
              obtain ⟨f1, f2⟩ := ihL (acc.1 +
                (cntA K (bmArr K up) (List.finRange K) fuel (rem ^^^ 2 ^ x.val) acc.2).1,
                (cntA K (bmArr K up) (List.finRange K) fuel (rem ^^^ 2 ^ x.val) acc.2).2) e2
              refine ⟨?_, f2⟩
              rw [f1]; simp only [e1]; ring
            · rw [if_neg hc, if_neg hc]
              obtain ⟨f1, f2⟩ := ihL acc hacc
              exact ⟨by rw [f1]; ring, f2⟩
        obtain ⟨r1, r2⟩ := fold (List.finRange K) (0, memo) hmemo
        have hS : ((List.finRange K).map fun x : Fin K =>
            if rem.testBit x.val && ((bmArr K up).getD x.val 0 &&& rem == 0) then
              cS K up (rem ^^^ 2 ^ x.val) else 0).sum = cS K up rem := by
          rw [← Fin.sum_univ_def, cS_rec K up rem hrem h0]
          refine sum_congr rfl fun x _ => ?_
          rw [bmArr_getD]
        refine ⟨?_, ?_⟩
        · rw [r1, zero_add, hS]
        · intro k hk
          rw [getD_set!] at hk ⊢
          split_ifs at hk ⊢ with hkr
          · obtain ⟨rfl, _⟩ := hkr
            rw [r1, zero_add, hS]
          · exact r2 k hk

theorem countA_eq_card (K : ℕ) (up : Array Nat) : countA K up = (extA K up).card := by
  have hK : 0 < 2 ^ K := pow_pos (by norm_num) K
  have h := (cntA_spec K up K (2 ^ K - 1) (Array.replicate (2 ^ K) 0) (by omega)
    (by rw [maskSet_full]; simp) (fun k hk => by
      exfalso; apply hk
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split_ifs <;> rfl)).1
  rw [countA, h, cS, maskSet_full, extA, card_ExtR]

end NoisyTournament.LB.G17

end
