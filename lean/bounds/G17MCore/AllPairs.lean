module

public import G17MCore.ShardU

/-! Module copy (namespace `...G17`) of `P3Core/AllPairs.lean` for the sharded g(17) certificate. -/

/-!
# All-pairs extension counts: computable core

For an entry's poset `P` (`up`), one top-down count on `P` (memo `mG`: counts of the upsets) and
one on the reversed poset (memo `mF`: counts of the downsets) give, for every pair `(a, b)`, the
number of linear extensions with `a` before `b`:

  `#{σ | σ a < σ b} = Σ_{D downset, a ∉ D, b ∉ D, a minimal outside D} e(P|D) · e(P|(Dᶜ \ {a}))`

(split each extension at `a`). `pairTab` accumulates the right-hand side over all masks `D` into
`N[a*K + b]`, using only memo entries that are present (a missing entry contributes `0`, so every
value is at most the true count; `MM33P3/GCert/AllPairs.lean`). `nEntOKA` is LB's per-entry check
with each count item `a:b:C` decided from `N` instead of a separate count of `P + a<b`.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

def fullU (K : Nat) : UInt64 := UInt64.ofNat (2 ^ K - 1)

/-- `x ∉ m`. -/
@[inline] def notIn (m : UInt64) (x : Nat) : Bool := (m &&& bitU x) == 0

/-- `bm[x] ⊆ m` (every element below `x` is in `m`). -/
@[inline] def subU (bm : Array UInt64) (m : UInt64) (x : Nat) : Bool :=
  let v := bm.getD x 0
  (v &&& m) == v

/-- `m` is a downset. -/
@[inline] def dsU (K : Nat) (bm : Array UInt64) (m : UInt64) : Bool :=
  (List.finRange K).all fun x => notIn m x.val || subU bm m x.val

/-- Count of the downset `mi` from the reversed-poset memo (`0` if absent). -/
@[inline] def apF (mF : Array Nat) (mi : Nat) : Nat := if mi = 0 then 1 else mF.getD mi 0 - 1

/-- Count of the upset `u` from the memo (`0` if absent). -/
@[inline] def apG (mG : Array Nat) (u : Nat) : Nat := if u = 0 then 1 else mG.getD u 0 - 1

/-- Add `w` to `N[a*K + b]` for every `b ∉ m`, `b ≠ a`. -/
@[inline] def addB (K : Nat) (m : UInt64) (a w : Nat) (N : Array Nat) : Array Nat :=
  (List.finRange K).foldl (fun N b =>
    if notIn m b.val && b.val != a then N.modify (a * K + b.val) (· + w) else N) N

/-- Terms of the downset `m` (weight `f = e(P|m)`), for every `a` minimal outside `m`. -/
@[inline] def addA (K : Nat) (bm : Array UInt64) (mG : Array Nat) (full m : UInt64) (f : Nat)
    (N : Array Nat) : Array Nat :=
  let c := full ^^^ m
  (List.finRange K).foldl (fun N a =>
    if notIn m a.val && subU bm m a.val then
      addB K m a.val (f * apG mG (c ^^^ bitU a.val).toNat) N
    else N) N

@[inline] def addM (K : Nat) (bm : Array UInt64) (mG mF : Array Nat) (full : UInt64) (N : Array Nat)
    (mi : Nat) : Array Nat :=
  let f := apF mF mi
  if f = 0 then N else
  let m := UInt64.ofNat mi
  if dsU K bm m then addA K bm mG full m f N else N

/-- Total count `e(P)` and the pair table. -/
def pairTab (K : Nat) (up : Array Nat) : Nat × Array Nat :=
  let bm := bmArrU K up
  let rG := cntU K bm (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)
  let rF := cntU K (bmArrU K (bmArr K up)) (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)
  (rG.1, (List.range (2 ^ K)).foldl (addM K bm rG.2 rF.2 (fullU K)) (Array.replicate (K * K) 0))

def nItemOKA (K : Nat) (look : Nat → Nat × Array Nat) (sz t : Nat) (up : Array Nat) (e : Nat)
    (N : Array Nat) : NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (decide (e - N.getD (b * K + a) 0 < 2 ^ (t - 1)) ||
        decide (e - N.getD (a * K + b) 0 < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < sz) &&
      decide ((look c).1 ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm (look c).2

def nEntOKA (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countU K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let p := pairTab K en.up; en.items.all (nItemOKA K look sz en.t en.up p.1 p.2)))

def partLineOKPA (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat)
    (parse : String → Option NEnt) (l : String) (i : Nat) : Bool :=
  match parse l with
  | some e => decide (e.info = look i) && nEntOKA K look sz e
  | none => false

def partOKPA (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (parse : String → Option NEnt)
    (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => partLineOKPA K look sz parse p.1 (off + p.2)

def topLineOKA (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat)
    (xs : List (Nat × Nat × Array Nat)) (l : String) (i : Nat) : Bool :=
  match parseXLine l with
  | some x => decide (x = look i) && xs.contains (i, x.1, x.2)
  | none => partLineOKPA K look sz parseNLine32 l i

def topPartOKA (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (xs : List (Nat × Nat × Array Nat))
    (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => topLineOKA K look sz xs p.1 (off + p.2)

end NoisyTournament.LB.G17

end
