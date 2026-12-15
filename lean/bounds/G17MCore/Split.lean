module

public import G17MCore.Checker

/-! Module copy (namespace `...G17`) of `P3Core/Split.lean` for the sharded g(17) certificate. -/

/-!
# Split negative certificates: computable core (no Mathlib, compiled to native code)

A large refutation certificate is checked in parts. The global entry list is the concatenation
of the parts; entry `i`'s claim and poset (`info`) come from a separate info table, read through
a lookup function `look`. Part `j` (entries `off, …, off + len - 1`) is accepted by `partOK` when
every line parses to an entry whose info equals `look (off + k)` and which passes the per-entry
check `nEntOKL` (LB's `nEntOK'` with the table lookup in place of an array lookup). Soundness
(`MM33P3/GCert/Split.lean`) holds for every lookup function: the info table is untrusted data,
only the per-part checks and the chain of offsets are needed.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

/-- LB's `nItemOK'` with a lookup function and table size. -/
def nItemOKL (K : Nat) (look : Nat → Nat × Array Nat) (sz t : Nat) (up : Array Nat) (e : Nat) :
    NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (let c := countA K (closureAdd K up a b); decide (min c (e - c) < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < sz) &&
      decide ((look c).1 ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm (look c).2

/-- LB's `nEntOK'` with a lookup function and table size. -/
def nEntOKL (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countA K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let e := countA K en.up; en.items.all (nItemOKL K look sz en.t en.up e)))

/-- Lines of a part file (nonempty lines; parts carry no header). -/
def partLines (s : String) : List String := (s.splitOn "\n").filter (· ≠ "")

/-- One line of part at global index `i`. -/
def partLineOK (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (l : String) (i : Nat) : Bool :=
  match parseNLine l with
  | some e => decide (e.info = look i) && nEntOKL K look sz e
  | none => false

/-- A part with global entries `off … off + len - 1`. -/
def partOK (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (s : String) (off len : Nat) : Bool :=
  let ls := partLines s
  ls.length == len && ls.zipIdx.all fun p => partLineOK K look sz p.1 (off + p.2)

/-- The parts' `(offset, length)` pairs tile `start … N - 1` in order. -/
def chainOK : List (Nat × Nat) → Nat → Nat → Bool
  | [], o, N => o == N
  | p :: ps, o, N => p.1 == o && chainOK ps (o + p.2) N

/-- Root entry: claim `T`, empty poset; at least one entry. -/
def splitHeadOK (K T : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) : Bool :=
  decide (0 < sz) && decide ((look 0).1 = T) && rootOK K (look 0).2

/-! ### Compact info table (untrusted data) -/

/-- Claims (one byte each) and posets (`K` rows of two bytes each). -/
structure InfoTab where
  K : Nat
  ts : ByteArray
  ps : ByteArray

def InfoTab.size (tab : InfoTab) : Nat := tab.ts.size

def InfoTab.look (tab : InfoTab) (i : Nat) : Nat × Array Nat :=
  ((tab.ts.get! i).toNat,
    ((List.range tab.K).map fun r =>
      (tab.ps.get! ((i * tab.K + r) * 2)).toNat +
        256 * (tab.ps.get! ((i * tab.K + r) * 2 + 1)).toNat).toArray)

structure InfoParse where
  ts : ByteArray
  ps : ByteArray
  cur : Nat
  phase : Nat

/-- Parse the info text: one line per entry, `t r0,r1,…,r(K-1)` (decimal claim, hex rows). -/
def parseInfoTab (K : Nat) (s : String) : InfoTab :=
  let st := String.foldl (fun (st : InfoParse) c =>
      if c = ' ' then { st with ts := st.ts.push st.cur.toUInt8, cur := 0, phase := 1 }
      else if c = ',' then
        { st with ps := (st.ps.push (st.cur % 256).toUInt8).push (st.cur / 256).toUInt8, cur := 0 }
      else if c = '\n' then
        if st.phase = 1 then
          { st with ps := (st.ps.push (st.cur % 256).toUInt8).push (st.cur / 256).toUInt8,
                    cur := 0, phase := 0 }
        else st
      else if st.phase = 0 then { st with cur := st.cur * 10 + (c.toNat - '0'.toNat) }
      else { st with cur := st.cur * 16 + hexDigit c })
    ⟨ByteArray.empty, ByteArray.empty, 0, 0⟩ s
  ⟨K, st.ts, st.ps⟩

end NoisyTournament.LB.G17

end
