import LBCore.Checker

/-! Executable checker for certificates that `K` players cannot be sorted in `r` comparisons.

An entry is a poset `up` (LB convention: bit `j` of row `i` means `i` precedes `j`) and a depth
`r`. It is accepted if its number of linear extensions exceeds `2^r`, or if it has at least two
extensions, `r ≥ 1`, and for every pair `i < j` that `up` leaves unrelated, one of the two
children (`i` before `j`, `j` before `i`, closed by Warshall) either has more than `2^(r-1)`
extensions or is relabelled by an explicit permutation onto an entry of depth at least `r - 1`.
Soundness: `MM33LC/SortLower.lean`. The parser is untrusted. -/
namespace MM33LC.SortLower

open NoisyTournament.LB.GCert

structure SWit where
  i : Nat
  j : Nat
  side : Bool
  idx : Nat
  perm : Array Nat
deriving Inhabited

structure SEnt where
  r : Nat
  up : Array Nat
  wits : List SWit
deriving Inhabited

def pairsK (K : Nat) : List (Nat × Nat) :=
  (List.range K).flatMap fun i => ((List.range K).filter (i < ·)).map fun j => (i, j)

def witOK (K : Nat) (cert : Array SEnt) (r : Nat) (c0 c1 : Array Nat) (w : SWit) : Bool :=
  match cert[w.idx]? with
  | some tgt => permOK K w.perm && relabelOK K (if w.side then c1 else c0) w.perm tgt.up &&
      decide (r - 1 ≤ tgt.r)
  | none => false

def pairOK (K : Nat) (cert : Array SEnt) (e : SEnt) (i j : Nat) : Bool :=
  relA e.up i j || relA e.up j i ||
    (let c0 := closureAdd K e.up i j
     let c1 := closureAdd K e.up j i
     decide (2 ^ (e.r - 1) < count K c0) || decide (2 ^ (e.r - 1) < count K c1) ||
       e.wits.any fun w => w.i == i && w.j == j && witOK K cert e.r c0 c1 w)

def entOK (K : Nat) (cert : Array SEnt) (e : SEnt) : Bool :=
  decide (e.up.size = K) &&
    (decide (2 ^ e.r < count K e.up) ||
      (decide (2 ≤ count K e.up) && decide (1 ≤ e.r) &&
        (pairsK K).all fun p => pairOK K cert e p.1 p.2))

def checkS (K T : Nat) (cert : Array SEnt) : Bool :=
  match cert[0]? with
  | some e0 => decide (e0.r = T) && decide (e0.up.size = K) && rootOK K e0.up &&
      cert.all (entOK K cert)
  | none => false

/-! Parser (untrusted). Line: `r h0,h1,...  i j side idx p0.p1....  ...` -/

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0

def parseHexN (s : String) : Nat := s.foldl (fun acc c => acc * 16 + hexVal c) 0

def parseWits : List String → List SWit
  | i :: j :: s :: k :: p :: rest =>
    (SWit.mk (i.toNat?.getD 0) (j.toNat?.getD 0) (s == "1") (k.toNat?.getD 0)
      ((p.splitOn ".").map fun x => x.toNat?.getD 0).toArray) :: parseWits rest
  | _ => []

def parseLine (l : String) : Option SEnt :=
  match (l.splitOn " ").filter (· ≠ "") with
  | r :: up :: rest => some (SEnt.mk (r.toNat?.getD 0)
      ((up.splitOn ",").map parseHexN).toArray (parseWits rest))
  | _ => none

def parseCert (s : String) : Array SEnt := ((s.splitOn "\n").filterMap parseLine).toArray

end MM33LC.SortLower
