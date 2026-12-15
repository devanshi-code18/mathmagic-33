import P3Core.AllPairs
open NoisyTournament.LB.GCert

namespace AP
def fullU (K : Nat) : UInt64 := UInt64.ofNat (2 ^ K - 1)
def memoOf (K : Nat) (bm : Array UInt64) : Nat × Array Nat :=
  cntU K bm (List.finRange K) K (fullU K) (Array.replicate (2 ^ K) 0)

/-- pair table: N[a*K+b] = lower bound of #extensions with a before b -/
def pairTab (K : Nat) (up : Array Nat) : Nat × Array Nat :=
  let bm := bmArrU K up
  let bmF := bmArrU K (bmArr K up)
  let (e, mG) := memoOf K bm
  let (_, mF) := memoOf K bmF
  let full := fullU K
  let N0 : Array Nat := Array.replicate (K * K) 0
  let N := (List.range (2 ^ K)).foldl (fun N mi =>
    let f := if mi = 0 then 2 else mF.getD mi 0
    if f = 0 then N else
    let m := UInt64.ofNat mi
    if !((List.finRange K).all fun x => (m &&& bitU x.val) == 0 || (bm.getD x.val 0 &&& ~~~m) == 0) then N else
    (List.finRange K).foldl (fun N a =>
      if (m &&& bitU a.val) == 0 && (bm.getD a.val 0 &&& ~~~m) == 0 then
        let u := ((full ^^^ m) ^^^ bitU a.val).toNat
        let g := if u = 0 then 2 else mG.getD u 0
        if g = 0 then N else
        let w := (f - 1) * (g - 1)
        (List.finRange K).foldl (fun N b =>
          if (m &&& bitU b.val) == 0 && b.val != a.val then N.modify (a.val * K + b.val) (· + w) else N) N
      else N) N) N0
  (e, N)

def nItemOKA (K : Nat) (look : Nat → Nat × Array Nat) (sz t : Nat) (up : Array Nat) (e : Nat) (N : Array Nat) :
    NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (decide (e - N.getD (b * K + a) 0 < 2 ^ (t - 1)) || decide (e - N.getD (a * K + b) 0 < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < sz) &&
      decide ((look c).1 ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm (look c).2

def nEntOKA (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countU K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let (e, N) := pairTab K en.up; en.items.all (nItemOKA K look sz en.t en.up e N)))
end AP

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
    let ok1 := ents.all (nEntOKU K tab.look tab.size)
    let t1 ← IO.monoMsNow
    let ok2 := ents.all (AP.nEntOKA K tab.look tab.size)
    let t2 ← IO.monoMsNow
    let ok3 := ents.all (nEntOKA K tab.look tab.size)
    let t3 ← IO.monoMsNow
    IO.println s!"countU {ok1} {(t1 - t0).toFloat / ents.length.toFloat} ms/entry; proto {ok2} {(t2 - t1).toFloat / ents.length.toFloat}; core nEntOKA {ok3} {(t3 - t2).toFloat / ents.length.toFloat} ms/entry"
    return 0
  | _ => return 2
