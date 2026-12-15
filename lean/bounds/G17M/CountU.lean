module

public import G17M.Shard
public import G17MCore.ShardU

/-! Module copy (namespace `...G17`) of `MM33P3/GCert/CountU.lean` for the sharded g(17) certificate. -/

/-!
# The UInt64 counter equals LB's verified counter

`cntU_eq`: for `K < 64` and table entries below `2^64`, `cntU` (UInt64 masks) computes exactly
what LB's `cntA` computes (same memo, same values), by induction on the fuel. Hence
`countU = countA` (`countU_eq_countA`), so `nEntOKU = nEntOKL` and the `U` versions of the shard
and top checks are sound (`shard_soundU`, `gNR_lt_of_topU`).
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

theorem bitU_toNat {x : ℕ} (hx : x < 64) : (bitU x).toNat = 2 ^ x := by
  have h2 : 2 ^ x < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hx
  have hxx : (UInt64.ofNat x).toNat = x := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lt_trans hx (by norm_num))]
  rw [bitU, UInt64.toNat_shiftLeft, UInt64.toNat_one, hxx, Nat.mod_eq_of_lt hx, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt h2]

theorem uint64_eq_zero_iff (u : UInt64) : u = 0 ↔ u.toNat = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_zero]

theorem uint64_beq_zero (u : UInt64) : (u == 0) = (u.toNat == 0) := by
  by_cases h : u = 0
  · subst h; simp
  · have : u.toNat ≠ 0 := fun h' => h ((uint64_eq_zero_iff u).2 h')
    simp [h, this]

theorem testU {rem : UInt64} {x : ℕ} (hx : x < 64) :
    ((rem &&& bitU x) != 0) = rem.toNat.testBit x := by
  rw [bne, uint64_beq_zero, UInt64.toNat_and, bitU_toNat hx, Nat.and_two_pow]
  cases rem.toNat.testBit x <;> simp

theorem xorU {rem : UInt64} {x : ℕ} (hx : x < 64) :
    (rem ^^^ bitU x).toNat = rem.toNat ^^^ 2 ^ x := by
  rw [UInt64.toNat_xor, bitU_toNat hx]

theorem getD_mapU (bm : Array ℕ) (i : ℕ) :
    (bm.map UInt64.ofNat).getD i 0 = UInt64.ofNat (bm.getD i 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases bm[i]? <;> rfl

theorem bmU {bm : Array ℕ} (hbm : ∀ i, bm.getD i 0 < 2 ^ 64) (rem : UInt64) (i : ℕ) :
    ((bm.map UInt64.ofNat).getD i 0 &&& rem == 0) = (bm.getD i 0 &&& rem.toNat == 0) := by
  rw [uint64_beq_zero, UInt64.toNat_and, getD_mapU, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (hbm i)]

/-- **`cntU` computes `cntA`.** -/
theorem cntU_eq (K : ℕ) (hK : K < 64) (bm : Array ℕ) (hbm : ∀ i, bm.getD i 0 < 2 ^ 64)
    (xs : List (Fin K)) : ∀ (fuel : ℕ) (rem : UInt64) (memo : Array ℕ),
      cntU K (bm.map UInt64.ofNat) xs fuel rem memo = cntA K bm xs fuel rem.toNat memo
  | 0, rem, memo => by
      simp only [cntU, cntA, uint64_eq_zero_iff]
  | fuel + 1, rem, memo => by
      have IH := cntU_eq K hK bm hbm xs fuel
      simp only [cntU, cntA, uint64_eq_zero_iff]
      split_ifs with h1 h2
      · rfl
      · rfl
      · have hstep : (fun (acc : ℕ × Array ℕ) (x : Fin K) =>
            if (rem &&& bitU x.val) != 0 && ((bm.map UInt64.ofNat).getD x.val 0 &&& rem == 0) then
              (acc.1 + (cntU K (bm.map UInt64.ofNat) xs fuel (rem ^^^ bitU x.val) acc.2).1,
                (cntU K (bm.map UInt64.ofNat) xs fuel (rem ^^^ bitU x.val) acc.2).2)
            else acc) =
            (fun (acc : ℕ × Array ℕ) (x : Fin K) =>
            if rem.toNat.testBit x.val && (bm.getD x.val 0 &&& rem.toNat == 0) then
              (acc.1 + (cntA K bm xs fuel (rem.toNat ^^^ 2 ^ x.val) acc.2).1,
                (cntA K bm xs fuel (rem.toNat ^^^ 2 ^ x.val) acc.2).2)
            else acc) := by
          funext acc x
          have hx : x.val < 64 := lt_trans x.2 hK
          rw [testU hx, bmU hbm, IH, xorU hx]
        simp only [hstep]

theorem belowMask_lt (K : ℕ) (up : Array ℕ) (x : ℕ) : belowMask K up x < 2 ^ K := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have := (testBit_belowMask K up x i).1 (by simpa using h)
  omega

theorem bmArr_lt (K : ℕ) (hK : K < 64) (up : Array ℕ) (i : ℕ) : (bmArr K up).getD i 0 < 2 ^ 64 := by
  have h64 : 2 ^ K ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hK.le
  by_cases hi : i < K
  · have := bmArr_getD K up ⟨i, hi⟩
    simp only at this
    rw [this]
    exact lt_of_lt_of_le (belowMask_lt K up i) h64
  · simp [bmArr, Array.getD_eq_getD_getElem?, hi]

/-- **`countU = countA`** for `K < 64`. -/
theorem countU_eq_countA {K : ℕ} (hK : K < 64) (up : Array ℕ) : countU K up = countA K up := by
  have h1 : (UInt64.ofNat (2 ^ K - 1)).toNat = 2 ^ K - 1 := by
    rw [UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have : 2 ^ K ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hK.le
    omega
  rw [countU, countA, bmArrU, cntU_eq K hK _ (bmArr_lt K hK up), h1]

theorem countU_eq_card {K : ℕ} (hK : K < 64) (up : Array ℕ) : countU K up = (extA K up).card := by
  rw [countU_eq_countA hK, countA_eq_card]

theorem countU_fun {K : ℕ} (hK : K < 64) : countU K = countA K :=
  funext (countU_eq_countA hK)

theorem nEntOKU_eq {K : ℕ} (hK : K < 64) : nEntOKU K = nEntOKL K := by
  funext look sz en
  have hi : nItemOKU K = nItemOKL K := by
    funext look sz t up e it
    cases it <;> simp only [nItemOKU, nItemOKL, countU_fun hK]
  simp only [nEntOKU, nEntOKL, countU_fun hK, hi]

theorem partLineOKPU_eq {K : ℕ} (hK : K < 64) : partLineOKPU K = partLineOKP K := by
  funext look sz parse l i
  unfold partLineOKPU partLineOKP
  rw [nEntOKU_eq hK]
  cases parse l <;> rfl

theorem partOKPU_eq {K : ℕ} (hK : K < 64) : partOKPU K = partOKP K := by
  funext look sz parse s off len
  unfold partOKPU partOKP
  rw [partLineOKPU_eq hK]

theorem topPartOKU_eq {K : ℕ} (hK : K < 64) : topPartOKU K = topPartOK K := by
  have hl : topLineOKU K = topLineOK K := by
    funext look sz xs l i
    unfold topLineOKU topLineOK
    rw [partLineOKPU_eq hK]
    cases parseXLine l <;> rfl
  funext look sz xs s off len
  unfold topPartOKU topPartOK
  rw [hl]

/-- `shard_sound` with the UInt64 counter. -/
theorem shard_soundU {K t N : ℕ} (hK : K < 64) {Q : Array ℕ} {look : ℕ → ℕ × Array ℕ}
    {parse : String → Option NEnt} (hhead : shardHeadOK t Q look N = true)
    (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, partOKPU K look N parse s p.1 p.2 = true) :
    ¬ canReach (extA K Q) t :=
  shard_sound hhead ps hchain (by rw [← partOKPU_eq hK]; exact hparts)

/-- `gNR_lt_of_top` with the UInt64 counter. -/
theorem gNR_lt_of_topU {K T N : ℕ} (hK : K < 64) {look : ℕ → ℕ × Array ℕ}
    {xs : List (ℕ × ℕ × Array ℕ)} (hhead : splitHeadOK K T look N = true)
    (hxs : ∀ x ∈ xs, ¬ canReach (extA K x.2.2) x.2.1)
    (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, topPartOKU K look N xs s p.1 p.2 = true) : gNR K < T :=
  gNR_lt_of_top hhead hxs ps hchain (by rw [← topPartOKU_eq hK]; exact hparts)

end NoisyTournament.LB.G17

end
