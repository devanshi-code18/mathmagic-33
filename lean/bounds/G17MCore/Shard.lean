module

public import G17MCore.Split

/-! Module copy (namespace `...G17`) of `P3Core/Shard.lean` for the sharded g(17) certificate. -/

/-!
# Sharded refutation certificates: computable core (no Mathlib, compiled to native code)

Extends the split checker (`P3Core/Split.lean`) for sharded refutations of `g(K) ≥ T` with
`K ≤ 24` (in particular `K = 17`):

* line parser `parseNLine32` with base-32 relabelling permutations (`0-9a-v`), as written by
  T4's `gsearch_big`;
* compact info table `InfoTab3` with 3-byte poset rows;
* `partOKP`: the split part check with the line parser as an argument;
* `shardHeadOK`: a shard's entry 0 is its root, claim `t` on the poset `Q`;
* `topPartOK`: a part of the top certificate, whose `X` lines are external entries (shard roots):
  their claim and poset must equal the table's and must be listed in `xs`, the external facts
  that the assembly theorem takes from the shard theorems.

All of this is untrusted plumbing except through the soundness theorems in
`MM33P3/GCert/Shard.lean`, which hold for every parser and every lookup function.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

/-- Base-32 digit (`0-9a-v`). -/
def b32Digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'v' then c.toNat - 'a'.toNat + 10 else 0

def parsePerm32 (s : String) : Array Nat :=
  if s = "-" then #[] else (s.toList.map b32Digit).toArray

def parseItem32 (s : String) : NItem :=
  match s.splitOn ":" with
  | [a, b, "C"] => .cnt (parseDec a) (parseDec b)
  | [a, b, d, c, p] => .ref (parseDec a) (parseDec b) (parseDec d) (parseDec c) (parsePerm32 p)
  | _ => .cnt 0 0

/-- Negative-certificate line with base-32 permutations. -/
def parseNLine32 (l : String) : Option NEnt :=
  (parseWords (words l)).map fun w =>
    ⟨w.1, parseDec w.2.1, parsePoset w.2.2.1, if w.1 then [] else w.2.2.2.map parseItem32⟩

/-- One line of a part, with a line parser argument. -/
def partLineOKP (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat)
    (parse : String → Option NEnt) (l : String) (i : Nat) : Bool :=
  match parse l with
  | some e => decide (e.info = look i) && nEntOKL K look sz e
  | none => false

/-- A part with global entries `off … off + len - 1`, with a line parser argument. -/
def partOKP (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (parse : String → Option NEnt)
    (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => partLineOKP K look sz parse p.1 (off + p.2)

/-- A shard's entry 0 is its root: claim `t` on the poset `Q`. -/
def shardHeadOK (t : Nat) (Q : Array Nat) (look : Nat → Nat × Array Nat) (sz : Nat) : Bool :=
  decide (0 < sz) && decide (look 0 = (t, Q))

/-- An external line `X id t P` (a shard root). -/
def parseXLine (l : String) : Option (Nat × Array Nat) :=
  match words l with
  | ["X", _, t, P] => some (parseDec t, parsePoset P)
  | _ => none

/-- One line of the top certificate: external (`X`, must be one of the facts `xs`) or checked. -/
def topLineOK (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat)
    (xs : List (Nat × Nat × Array Nat)) (l : String) (i : Nat) : Bool :=
  match parseXLine l with
  | some x => decide (x = look i) && xs.contains (i, x.1, x.2)
  | none => partLineOKP K look sz parseNLine32 l i

/-- A part of the top certificate. -/
def topPartOK (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (xs : List (Nat × Nat × Array Nat))
    (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => topLineOK K look sz xs p.1 (off + p.2)

/-! ### Compact info table with 3-byte rows (untrusted data) -/

structure InfoTab3 where
  K : Nat
  ts : ByteArray
  ps : ByteArray

def InfoTab3.size (tab : InfoTab3) : Nat := tab.ts.size

def InfoTab3.look (tab : InfoTab3) (i : Nat) : Nat × Array Nat :=
  ((tab.ts.get! i).toNat,
    ((List.range tab.K).map fun r =>
      let o := (i * tab.K + r) * 3
      (tab.ps.get! o).toNat + 256 * (tab.ps.get! (o + 1)).toNat +
        65536 * (tab.ps.get! (o + 2)).toNat).toArray)

def push3 (b : ByteArray) (v : Nat) : ByteArray :=
  ((b.push (v % 256).toUInt8).push ((v / 256) % 256).toUInt8).push ((v / 65536) % 256).toUInt8

/-- Parse the info text: one line per entry, `t r0,r1,…,r(K-1)` (decimal claim, hex rows). -/
def parseInfoTab3 (K : Nat) (s : String) : InfoTab3 :=
  let st := String.foldl (fun (st : InfoParse) c =>
      if c = ' ' then { st with ts := st.ts.push st.cur.toUInt8, cur := 0, phase := 1 }
      else if c = ',' then { st with ps := push3 st.ps st.cur, cur := 0 }
      else if c = '\n' then
        if st.phase = 1 then { st with ps := push3 st.ps st.cur, cur := 0, phase := 0 } else st
      else if st.phase = 0 then { st with cur := st.cur * 10 + (c.toNat - '0'.toNat) }
      else { st with cur := st.cur * 16 + hexDigit c })
    ⟨ByteArray.empty, ByteArray.empty, 0, 0⟩ s
  ⟨K, st.ts, st.ps⟩

end NoisyTournament.LB.G17

end
