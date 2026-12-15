module

public import G17MCore.Shard
public import G17MCore.CountU

/-! Module copy (namespace `...G17`) of `P3Core/ShardU.lean` for the sharded g(17) certificate. -/

/-! Shard and top-certificate checks with the UInt64 counter `countU` (`nEntOKU` in place of
`nEntOKL`); proved equal to the `countA` versions for `K < 64` in `MM33P3/GCert/CountU.lean`. -/

@[expose] public section

namespace NoisyTournament.LB.G17

def partLineOKPU (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat)
    (parse : String → Option NEnt) (l : String) (i : Nat) : Bool :=
  match parse l with
  | some e => decide (e.info = look i) && nEntOKU K look sz e
  | none => false

def partOKPU (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (parse : String → Option NEnt)
    (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => partLineOKPU K look sz parse p.1 (off + p.2)

def topLineOKU (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat)
    (xs : List (Nat × Nat × Array Nat)) (l : String) (i : Nat) : Bool :=
  match parseXLine l with
  | some x => decide (x = look i) && xs.contains (i, x.1, x.2)
  | none => partLineOKPU K look sz parseNLine32 l i

def topPartOKU (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (xs : List (Nat × Nat × Array Nat))
    (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => topLineOKU K look sz xs p.1 (off + p.2)

end NoisyTournament.LB.G17

end
