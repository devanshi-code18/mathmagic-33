module

public import G17MCore.Checker

/-! Module copy (namespace `...G17`) of `P3Core/CountU.lean` for the sharded g(17) certificate. -/

/-!
# Faster linear-extension counter (UInt64 masks): computable core

`cntU` is LB's `cntA` (top-down memo over the remaining set, memo value + 1) with the remaining
set held as a `UInt64` and the bit operations done on `UInt64` instead of `Nat`; it is proved equal
to `cntA` for `K < 64` (`MM33P3/GCert/CountU.lean`). `nEntOKU` etc. are the split / shard checks
with `countU` in place of `countA`.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

def bitU (x : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat x

def cntU (K : Nat) (bm : Array UInt64) (xs : List (Fin K)) :
    Nat → UInt64 → Array Nat → Nat × Array Nat
  | 0, rem, memo => if rem = 0 then (1, memo) else (0, memo)
  | fuel + 1, rem, memo =>
    if rem = 0 then (1, memo) else
    if memo.getD rem.toNat 0 ≠ 0 then (memo.getD rem.toNat 0 - 1, memo) else
      let r := xs.foldl (fun (acc : Nat × Array Nat) (x : Fin K) =>
          if (rem &&& bitU x.val) != 0 && (bm.getD x.val 0 &&& rem == 0) then
            let q := cntU K bm xs fuel (rem ^^^ bitU x.val) acc.2
            (acc.1 + q.1, q.2)
          else acc) (0, memo)
      (r.1, r.2.set! rem.toNat (r.1 + 1))

def bmArrU (K : Nat) (up : Array Nat) : Array UInt64 := (bmArr K up).map UInt64.ofNat

/-- Number of linear extensions (UInt64 masks; equal to `countA` for `K < 64`). -/
def countU (K : Nat) (up : Array Nat) : Nat :=
  (cntU K (bmArrU K up) (List.finRange K) K (UInt64.ofNat (2 ^ K - 1))
    (Array.replicate (2 ^ K) 0)).1

def nItemOKU (K : Nat) (look : Nat → Nat × Array Nat) (sz t : Nat) (up : Array Nat) (e : Nat) :
    NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (let c := countU K (closureAdd K up a b); decide (min c (e - c) < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < sz) &&
      decide ((look c).1 ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm (look c).2

def nEntOKU (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countU K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let e := countU K en.up; en.items.all (nItemOKU K look sz en.t en.up e)))

end NoisyTournament.LB.G17

end
