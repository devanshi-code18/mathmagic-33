module

public import Std.Data.HashMap

/-! Module copy (namespace `...G17`) of `LBCore/Checker.lean` for the sharded g(17) certificate. -/

/-!
# g(K) certificate checker: computable core (no Mathlib)

All functions run by the certificate checks live here, so this module can be compiled to native
code. Their meaning is proved in `MM33LB/GCert/*.lean`:
* `Poset.lean`: `closureAdd`, `mapMask`, `permOK`, `relabelOK`;
* `Count.lean`: `count` = number of linear extensions;
* `Check.lean`: soundness of `checkPos` / `checkNeg`, and of the witness orders `validOrder`.
The parsers at the end are untrusted.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

/-- Row `i` of a poset (0 if absent). Bit `j` of row `i`: `i` precedes `j`. -/
def row (up : Array Nat) (i : Nat) : Nat := up.getD i 0

/-- Relation bit `i ≺ j`. -/
def relA (up : Array Nat) (i j : Nat) : Bool := (row up i).testBit j

/-- `row i |= v`. -/
def orRow (up : Array Nat) (i v : Nat) : Array Nat := up.modify i (· ||| v)

/-- One Warshall update: if `i ≺ k` then `row i |= row k`. -/
def step (up : Array Nat) (i k : Nat) : Array Nat :=
  if relA up i k then orRow up i (row up k) else up

/-- Inner Warshall loop for a fixed pivot `k`. -/
def stepAll (K : Nat) (up : Array Nat) (k : Nat) : Array Nat :=
  (List.range K).foldl (fun acc i => step acc i k) up

/-- Warshall closure. -/
def warshall (K : Nat) (up : Array Nat) : Array Nat :=
  (List.range K).foldl (fun acc k => stepAll K acc k) up

/-- Add `a ≺ b` (no closure). -/
def addEdge (up : Array Nat) (a b : Nat) : Array Nat := orRow up a (2 ^ b)

/-- Add `a ≺ b` and close transitively. -/
def closureAdd (K : Nat) (up : Array Nat) (a b : Nat) : Array Nat := warshall K (addEdge up a b)

/-- Image of a row mask under `perm`. -/
def mapMask (K : Nat) (m : Nat) (perm : Array Nat) : Nat :=
  (List.range K).foldl (fun acc j => if m.testBit j then acc ||| 2 ^ (perm.getD j 0) else acc) 0

/-- `perm` is a permutation of `0..K-1`. -/
def permOK (K : Nat) (perm : Array Nat) : Bool :=
  (List.range K).all (fun i => decide (perm.getD i 0 < K)) &&
    (List.range K).all fun i => (List.range K).all fun j =>
      decide (i = j) || perm.getD i 0 != perm.getD j 0

/-- Relabelling `child` by `perm` gives exactly `target`. -/
def relabelOK (K : Nat) (child perm target : Array Nat) : Bool :=
  (List.range K).all fun i => mapMask K (row child i) perm == row target (perm.getD i 0)

/-! ### Counting linear extensions (subset DP) -/

/-- Mask of the elements below `x`. -/
def belowMask (K : Nat) (up : Array Nat) (x : Nat) : Nat :=
  (List.range K).foldl (fun acc i => if relA up i x then acc ||| 2 ^ i else acc) 0

/-- Table of below-masks. -/
def bmArr (K : Nat) (up : Array Nat) : Array Nat := ((List.range K).map (belowMask K up)).toArray

/-- One DP entry: `D[m] = Σ_{x ∈ m minimal} D[m \ {x}]`, `D[0] = 1`. -/
def dpStep (K : Nat) (bm arr : Array Nat) (m : Nat) : Nat :=
  if m = 0 then 1 else
    ((List.finRange K).map fun (x : Fin K) =>
      if m.testBit x.val && (bm.getD x.val 0 &&& m == 0) then arr.getD (m ^^^ 2 ^ x.val) 0
      else 0).sum

/-- The DP table over all masks `< 2^K`. -/
def dpArr (K : Nat) (up : Array Nat) : Array Nat :=
  let bm := bmArr K up
  (List.range (2 ^ K)).foldl (fun arr m => arr.push (dpStep K bm arr m)) #[]

/-- Number of linear extensions. -/
def count (K : Nat) (up : Array Nat) : Nat := (dpArr K up).getD (2 ^ K - 1) 0

/-- Memoized top-down count of the valid orderings of the set `rem` (fuel bounds the size). -/
def cntM (K : Nat) (bm : Array Nat) : Nat → Nat → Std.HashMap Nat Nat → Nat × Std.HashMap Nat Nat
  | 0, rem, memo => if rem = 0 then (1, memo) else (0, memo)
  | fuel + 1, rem, memo =>
    if rem = 0 then (1, memo) else
    match memo[rem]? with
    | some v => (v, memo)
    | none =>
      let r := (List.finRange K).foldl (fun (acc : Nat × Std.HashMap Nat Nat) (x : Fin K) =>
          if rem.testBit x.val && (bm.getD x.val 0 &&& rem == 0) then
            let q := cntM K bm fuel (rem ^^^ 2 ^ x.val) acc.2
            (acc.1 + q.1, q.2)
          else acc) (0, memo)
      (r.1, r.2.insert rem r.1)

/-- Memoized count with an array memo (`0` = unknown, else value + 1); `xs` = all elements. -/
def cntA (K : Nat) (bm : Array Nat) (xs : List (Fin K)) :
    Nat → Nat → Array Nat → Nat × Array Nat
  | 0, rem, memo => if rem = 0 then (1, memo) else (0, memo)
  | fuel + 1, rem, memo =>
    if rem = 0 then (1, memo) else
    if memo.getD rem 0 ≠ 0 then (memo.getD rem 0 - 1, memo) else
      let r := xs.foldl (fun (acc : Nat × Array Nat) (x : Fin K) =>
          if rem.testBit x.val && (bm.getD x.val 0 &&& rem == 0) then
            let q := cntA K bm xs fuel (rem ^^^ 2 ^ x.val) acc.2
            (acc.1 + q.1, q.2)
          else acc) (0, memo)
      (r.1, r.2.set! rem (r.1 + 1))

/-- Number of linear extensions (array-memoized; proved equal to the number of extensions). -/
def countA (K : Nat) (up : Array Nat) : Nat :=
  (cntA K (bmArr K up) (List.finRange K) K (2 ^ K - 1) (Array.replicate (2 ^ K) 0)).1

/-- Number of linear extensions (memoized; proved equal to `count`). -/
def countM (K : Nat) (up : Array Nat) : Nat := (cntM K (bmArr K up) K (2 ^ K - 1) {}).1

/-! ### Witness linear extensions (cheap nonemptiness / two-element checks) -/

/-- Duplicate-free check. -/
def nodupB {K : Nat} : List (Fin K) → Bool
  | [] => true
  | x :: l => !(l.contains x) && nodupB l

/-- Every element is minimal among itself and the later elements. -/
def goodB {K : Nat} (r : Fin K → Fin K → Bool) : List (Fin K) → Bool
  | [] => true
  | x :: l => (r x x == false) && l.all (fun y => r y x == false) && goodB r l

/-- A list is a linear extension of the poset. -/
def validOrder (K : Nat) (up : Array Nat) (l : List (Fin K)) : Bool :=
  l.length == K && nodupB l && goodB (fun a b => relA up a b) l

/-- Greedy topological order (untrusted; checked by `validOrder`). `fromMin`: smallest available
label first, else largest. -/
def topo (K : Nat) (up : Array Nat) (fromMin : Bool) : List (Fin K) :=
  go K []
where
  go : Nat → List (Fin K) → List (Fin K)
    | 0, acc => acc.reverse
    | f + 1, acc =>
      let cands := (List.finRange K).filter fun x =>
        !acc.contains x && (List.finRange K).all fun y => acc.contains y || !relA up y x
      match (if fromMin then cands.head? else cands.getLast?) with
      | none => acc.reverse
      | some x => go f (x :: acc)

/-- The poset has a linear extension (witness). -/
def nonemptyW (K : Nat) (up : Array Nat) : Bool := validOrder K up (topo K up true)

/-- The poset has two distinct linear extensions (witnesses). -/
def twoW (K : Nat) (up : Array Nat) : Bool :=
  validOrder K up (topo K up true) && validOrder K up (topo K up false) &&
    (topo K up true != topo K up false)

/-! ### Certificates -/

/-- The root poset has no relations. -/
def rootOK (K : Nat) (up : Array Nat) : Bool := (List.range K).all fun i => row up i == 0

structure PEnt where
  t : Nat
  up : Array Nat
  a : Nat
  b : Nat
  c1 : Nat
  p1 : Array Nat
  c2 : Nat
  p2 : Array Nat
deriving Inhabited

def pChildOK (K : Nat) (cert : Array PEnt) (t : Nat) (child : Array Nat) (c : Nat)
    (perm : Array Nat) : Bool :=
  if t = 2 then twoW K child
  else decide (c < cert.size) && decide (t - 1 ≤ (cert.getD c default).t) && permOK K perm &&
    relabelOK K child perm (cert.getD c default).up

def pEntOK (K : Nat) (cert : Array PEnt) (e : PEnt) : Bool :=
  decide (e.up.size = K) && decide (2 ≤ e.t) && decide (e.a < K) && decide (e.b < K) &&
    nonemptyW K e.up &&
    pChildOK K cert e.t (closureAdd K e.up e.a e.b) e.c1 e.p1 &&
    pChildOK K cert e.t (closureAdd K e.up e.b e.a) e.c2 e.p2

/-- Positive certificate check (claims `g(K) ≥ T`). -/
def checkPos (K T : Nat) (cert : Array PEnt) : Bool :=
  decide (0 < cert.size) && decide ((cert.getD 0 default).t = T) &&
    rootOK K (cert.getD 0 default).up && cert.all (pEntOK K cert)

inductive NItem where
  | cnt (a b : Nat)
  | ref (a b d c : Nat) (perm : Array Nat)
deriving Inhabited

structure NEnt where
  isE : Bool
  t : Nat
  up : Array Nat
  items : List NItem
deriving Inhabited

def NItem.pairIs : NItem → Nat → Nat → Bool
  | .cnt a b, x, y => a == x && b == y
  | .ref a b _ _ _, x, y => a == x && b == y

def nItemOK (K : Nat) (cert : Array NEnt) (t : Nat) (up : Array Nat) (e : Nat) : NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (let c := countA K (closureAdd K up a b); decide (min c (e - c) < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < cert.size) &&
      decide ((cert.getD c default).t ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm
        (cert.getD c default).up

def coversOK (K : Nat) (up : Array Nat) (items : List NItem) : Bool :=
  (List.range K).all fun a => (List.range K).all fun b =>
    !(decide (a < b)) || relA up a b || relA up b a || items.any (fun it => it.pairIs a b)

def nEntOK (K : Nat) (cert : Array NEnt) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countA K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let e := countA K en.up; en.items.all (nItemOK K cert en.t en.up e)))

/-- Negative certificate check (claims `g(K) < T`). -/
def checkNeg (K T : Nat) (cert : Array NEnt) : Bool :=
  decide (0 < cert.size) && decide ((cert.getD 0 default).t = T) &&
    rootOK K (cert.getD 0 default).up && cert.all (nEntOK K cert)

/-! ### Negative certificates without materialising all items -/

def NEnt.info (e : NEnt) : Nat × Array Nat := (e.t, e.up)

def nItemOK' (K : Nat) (mt : Array (Nat × Array Nat)) (t : Nat) (up : Array Nat) (e : Nat) :
    NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (let c := countA K (closureAdd K up a b); decide (min c (e - c) < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < mt.size) &&
      decide ((mt.getD c default).1 ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm
        (mt.getD c default).2

def nEntOK' (K : Nat) (mt : Array (Nat × Array Nat)) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countA K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let e := countA K en.up; en.items.all (nItemOK' K mt en.t en.up e)))

/-! ### Parsers (untrusted) -/

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHex (s : String) : Nat := s.foldl (fun acc c => acc * 16 + hexDigit c) 0

def parseDec (s : String) : Nat := s.toNat?.getD 0

def parsePoset (s : String) : Array Nat := ((s.splitOn ",").map parseHex).toArray

def parsePerm (s : String) : Array Nat :=
  if s = "-" then #[] else (s.toList.map hexDigit).toArray

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

def parsePLine (l : String) : Option PEnt :=
  match words l with
  | ["P", _, t, P, a, b, c1, p1, c2, p2] =>
      some ⟨parseDec t, parsePoset P, parseDec a, parseDec b, parseDec c1, parsePerm p1,
        parseDec c2, parsePerm p2⟩
  | _ => none

/-- Positive certificate: the entries in file order (ids are 0, 1, 2, ... in order). -/
def parsePos (s : String) : Array PEnt :=
  (((s.splitOn "\n").drop 1).filterMap parsePLine).toArray

def parseItem (s : String) : NItem :=
  match s.splitOn ":" with
  | [a, b, "C"] => .cnt (parseDec a) (parseDec b)
  | [a, b, d, c, p] => .ref (parseDec a) (parseDec b) (parseDec d) (parseDec c) (parsePerm p)
  | _ => .cnt 0 0

/-- Split a negative-certificate line into kind, claim, poset, items. -/
def parseWords : List String → Option (Bool × String × String × List String)
  | "E" :: _ :: t :: P :: rest => some (true, t, P, rest)
  | "N" :: _ :: t :: P :: rest => some (false, t, P, rest)
  | _ => none

def parseNLine (l : String) : Option NEnt :=
  (parseWords (words l)).map fun w =>
    ⟨w.1, parseDec w.2.1, parsePoset w.2.2.1, if w.1 then [] else w.2.2.2.map parseItem⟩

/-- Negative certificate: the entries in file order. -/
def parseNeg (s : String) : Array NEnt :=
  (((s.splitOn "\n").drop 1).filterMap parseNLine).toArray

/-- Streaming negative check of a certificate file's text: the entries' claims and posets are
kept in an array, each line's items are parsed, checked and discarded. -/
def checkNegS (K T : Nat) (s : String) : Bool :=
  let lines := (s.splitOn "\n").drop 1
  let mt := (lines.filterMap fun l => (parseNLine l).map NEnt.info).toArray
  decide (0 < mt.size) && decide ((mt.getD 0 default).1 = T) &&
    rootOK K (mt.getD 0 default).2 &&
    lines.all fun l => match parseNLine l with
      | some e => nEntOK' K mt e
      | none => true

/-- Claim and poset of a negative-certificate line, without parsing its items. -/
def parseNInfo (l : String) : Option (Nat × Array Nat) :=
  (parseWords (words l)).map fun w => (parseDec w.2.1, parsePoset w.2.2.1)

def negLines (s : String) : List String := (s.splitOn "\n").drop 1

def negInfo (lines : List String) : Array (Nat × Array Nat) := (lines.filterMap parseNInfo).toArray

def negHeadOK (K T : Nat) (mt : Array (Nat × Array Nat)) : Bool :=
  decide (0 < mt.size) && decide ((mt.getD 0 default).1 = T) && rootOK K (mt.getD 0 default).2

def lineOK (K : Nat) (mt : Array (Nat × Array Nat)) (l : String) : Bool :=
  match parseNLine l with
  | some e => nEntOK' K mt e
  | none => true

/-- Check of the lines `lo, …, lo + len - 1` of a negative certificate (plus its root). -/
def negChunkOK (K T : Nat) (s : String) (lo len : Nat) : Bool :=
  let lines := negLines s
  let mt := negInfo lines
  negHeadOK K T mt && ((lines.drop lo).take len).all (lineOK K mt)

/-- Interleaved chunk `r` of `n`: the lines whose index is `≡ r (mod n)` (plus the root). -/
def negChunkModOK (K T : Nat) (s : String) (r n : Nat) : Bool :=
  let lines := negLines s
  let mt := negInfo lines
  negHeadOK K T mt && lines.zipIdx.all fun p => p.2 % n != r || lineOK K mt p.1

end NoisyTournament.LB.G17

end
