import P3Core.Shard
open NoisyTournament.LB.GCert

namespace SB
/-- UInt64 masks, Nat memo (value + 1), same recursion as `cntA`. -/
partial def cntU (K : Nat) (bm : Array UInt64) (rem : UInt64) (memo : Array Nat) : Nat × Array Nat :=
  if rem = 0 then (1, memo) else
  let v := memo.getD rem.toNat 0
  if v ≠ 0 then (v - 1, memo) else
    let rec loop (x : Nat) (acc : Nat) (memo : Array Nat) : Nat × Array Nat :=
      if x < K then
        let b : UInt64 := (1 : UInt64) <<< x.toUInt64
        if (rem &&& b) != 0 && (bm.getD x 0 &&& rem) == 0 then
          let q := cntU K bm (rem ^^^ b) memo
          loop (x + 1) (acc + q.1) q.2
        else loop (x + 1) acc memo
      else (acc, memo)
    let r := loop 0 0 memo
    (r.1, r.2.set! rem.toNat (r.1 + 1))

def countU (K : Nat) (up : Array Nat) : Nat :=
  (cntU K ((bmArr K up).map (·.toUInt64)) ((1 <<< K.toUInt64) - 1) (Array.replicate (2 ^ K) 0)).1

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
end SB

def main (args : List String) : IO UInt32 := do
  match args with
  | [k, fi, fp, n, step] =>
    let K := k.toNat!
    let tab := parseInfoTab3 K (← IO.FS.readFile fi)
    let ls := partLines (← IO.FS.readFile fp)
    let st := step.toNat!
    let sample := (ls.zipIdx.filter fun p => p.2 % st == 0).take n.toNat!
    let ents := sample.filterMap fun p => parseNLine32 p.1
    IO.println s!"{ents.length} sample entries (every {st}th)"
    let t0 ← IO.monoMsNow
    let ok1 := ents.all (nEntOKL K tab.look tab.size)
    let t1 ← IO.monoMsNow
    let ok2 := ents.all (SB.nEntOKU K tab.look tab.size)
    let t2 ← IO.monoMsNow
    IO.println s!"nEntOKL {ok1} {t1 - t0} ms ({(t1 - t0).toFloat / ents.length.toFloat} ms/entry); countU variant {ok2} {t2 - t1} ms ({(t2 - t1).toFloat / ents.length.toFloat} ms/entry)"
    return 0
  | _ => return 2
