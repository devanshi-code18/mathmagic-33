import LBCore.Checker
open NoisyTournament.LB.GCert

namespace Fast
/-- tight loop over elements, Nat masks -/
partial def cntF (K : Nat) (bm : Array Nat) : Nat → Nat → Array Nat → Nat × Array Nat
  | 0, rem, memo => if rem = 0 then (1, memo) else (0, memo)
  | fuel + 1, rem, memo =>
    if rem = 0 then (1, memo) else
    let v := memo.getD rem 0
    if v ≠ 0 then (v - 1, memo) else
      let rec loop (x : Nat) (acc : Nat) (memo : Array Nat) : Nat × Array Nat :=
        if h : x < K then
          if rem.testBit x && (bm.getD x 0 &&& rem == 0) then
            let q := cntF K bm fuel (rem ^^^ (1 <<< x)) memo
            loop (x + 1) (acc + q.1) q.2
          else loop (x + 1) acc memo
        else (acc, memo)
      let r := loop 0 0 memo
      (r.1, r.2.set! rem (r.1 + 1))

def countF (K : Nat) (up : Array Nat) : Nat :=
  (cntF K (bmArr K up) K (2 ^ K - 1) (Array.replicate (2 ^ K) 0)).1

/-- UInt64 version with ByteArray-free UInt64 array memo -/
partial def cntU (K : Nat) (bm : Array UInt64) : Nat → UInt64 → Array UInt64 → UInt64 × Array UInt64
  | 0, rem, memo => if rem = 0 then (1, memo) else (0, memo)
  | fuel + 1, rem, memo =>
    if rem = 0 then (1, memo) else
    let v := memo.getD rem.toNat 0
    if v ≠ 0 then (v - 1, memo) else
      let rec loop (x : Nat) (acc : UInt64) (memo : Array UInt64) : UInt64 × Array UInt64 :=
        if h : x < K then
          let b : UInt64 := (1 : UInt64) <<< x.toUInt64
          if (rem &&& b) != 0 && (bm.getD x 0 &&& rem == 0) then
            let q := cntU K bm fuel (rem ^^^ b) memo
            loop (x + 1) (acc + q.1) q.2
          else loop (x + 1) acc memo
        else (acc, memo)
      let r := loop 0 0 memo
      (r.1, r.2.set! rem.toNat (r.1 + 1))

def countU (K : Nat) (up : Array Nat) : Nat :=
  let bm := (bmArr K up).map (·.toUInt64)
  (cntU K bm K ((1 <<< K.toUInt64) - 1) (Array.replicate (2 ^ K) 0)).1.toNat

/-- stamped memo: stamps and values reused across counts -/
partial def cntS (K : Nat) (bm : Array Nat) (cur : Nat) : Nat → Nat → Array Nat → Array Nat → Nat × Array Nat × Array Nat
  | 0, rem, st, vs => if rem = 0 then (1, st, vs) else (0, st, vs)
  | fuel + 1, rem, st, vs =>
    if rem = 0 then (1, st, vs) else
    if st.getD rem 0 == cur then (vs.getD rem 0, st, vs) else
      let rec loop (x : Nat) (acc : Nat) (st vs : Array Nat) : Nat × Array Nat × Array Nat :=
        if h : x < K then
          if rem.testBit x && (bm.getD x 0 &&& rem == 0) then
            let q := cntS K bm cur fuel (rem ^^^ (1 <<< x)) st vs
            loop (x + 1) (acc + q.1) q.2.1 q.2.2
          else loop (x + 1) acc st vs
        else (acc, st, vs)
      let r := loop 0 0 st vs
      (r.1, r.2.1.set! rem cur, r.2.2.set! rem r.1)
end Fast

def main (args : List String) : IO UInt32 := do
  match args with
  | [k, f, mode] =>
    let K := k.toNat!
    let s ← IO.FS.readFile f
    let lines := (s.splitOn "\n").filter (· ≠ "")
    let ents := lines.filterMap parseNLine
    let t0 ← IO.monoMsNow
    let mut tot := 0
    let mut nc := 0
    let mut st : Array Nat := Array.replicate (2 ^ K) 0
    let mut vs : Array Nat := Array.replicate (2 ^ K) 0
    let mut cur := 0
    for e in ents do
      for it in e.items do
        match it with
        | .cnt a b =>
          let up' := closureAdd K e.up a b
          let c ← if mode == "S" then do
              cur := cur + 1
              let r := Fast.cntS K (bmArr K up') cur K (2 ^ K - 1) st vs
              st := r.2.1; vs := r.2.2
              pure r.1
            else pure (if mode == "A" then countA K up' else if mode == "F" then Fast.countF K up' else Fast.countU K up')
          tot := tot + c % 1000
          nc := nc + 1
        | _ => pure ()
    let t1 ← IO.monoMsNow
    IO.println s!"mode {mode}: {nc} counts, checksum {tot}, {t1 - t0} ms"
    return 0
  | _ => return 2
