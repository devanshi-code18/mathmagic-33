import LBCore.Checker

/-!
# Split positive certificates: computable core (compiled to native code)

A large positive certificate (strategy DAG) is checked in parts. Entry `i`'s claim and poset come
from an untrusted info table read through a lookup function `look`. Part `j` (entries
`off … off + len - 1`) is accepted by `pPartOK` when every line parses to an entry whose claim and
poset equal `look (off + k)` and which passes LB's per-entry check `pEntOK` with `look` in place
of the certificate array (`pEntOKL`). Soundness (`Q2/PSplit.lean`) holds for every lookup.
Rows are stored in three bytes, so `K ≤ 24`.
-/

namespace NoisyTournament.LB.GCert

/-- LB's `pChildOK` with a lookup function and table size. -/
def pChildOKL (K : Nat) (look : Nat → Nat × Array Nat) (sz t : Nat) (child : Array Nat) (c : Nat)
    (perm : Array Nat) : Bool :=
  if t = 2 then twoW K child
  else decide (c < sz) && decide (t - 1 ≤ (look c).1) && permOK K perm &&
    relabelOK K child perm (look c).2

/-- LB's `pEntOK` with a lookup function and table size. -/
def pEntOKL (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (e : PEnt) : Bool :=
  decide (e.up.size = K) && decide (2 ≤ e.t) && decide (e.a < K) && decide (e.b < K) &&
    nonemptyW K e.up &&
    pChildOKL K look sz e.t (closureAdd K e.up e.a e.b) e.c1 e.p1 &&
    pChildOKL K look sz e.t (closureAdd K e.up e.b e.a) e.c2 e.p2

def PEnt.info (e : PEnt) : Nat × Array Nat := (e.t, e.up)

/-- Lines of a part file (nonempty lines; parts carry no header). -/
def pPartLines (s : String) : List String := (s.splitOn "\n").filter (· ≠ "")

def pPartLineOK (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (l : String) (i : Nat) : Bool :=
  match parsePLine l with
  | some e => decide (e.info = look i) && pEntOKL K look sz e
  | none => false

/-- A part with global entries `off … off + len - 1`. -/
def pPartOK (K : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) (s : String) (off len : Nat) :
    Bool :=
  let ls := pPartLines s
  ls.length == len && ls.zipIdx.all fun p => pPartLineOK K look sz p.1 (off + p.2)

/-- The parts' `(offset, length)` pairs tile `start … N - 1` in order. -/
def pChainOK : List (Nat × Nat) → Nat → Nat → Bool
  | [], o, N => o == N
  | p :: ps, o, N => p.1 == o && pChainOK ps (o + p.2) N

/-- Root entry: claim `T`, empty poset; at least one entry. -/
def pHeadOK (K T : Nat) (look : Nat → Nat × Array Nat) (sz : Nat) : Bool :=
  decide (0 < sz) && decide ((look 0).1 = T) && rootOK K (look 0).2

/-! ### Compact info table (untrusted data), three bytes per row -/

structure InfoTab3 where
  K : Nat
  ts : ByteArray
  ps : ByteArray

def InfoTab3.size (tab : InfoTab3) : Nat := tab.ts.size

def InfoTab3.look (tab : InfoTab3) (i : Nat) : Nat × Array Nat :=
  ((tab.ts.get! i).toNat,
    ((List.range tab.K).map fun r =>
      (tab.ps.get! ((i * tab.K + r) * 3)).toNat +
        256 * (tab.ps.get! ((i * tab.K + r) * 3 + 1)).toNat +
        65536 * (tab.ps.get! ((i * tab.K + r) * 3 + 2)).toNat).toArray)

structure InfoParse3 where
  ts : ByteArray
  ps : ByteArray
  cur : Nat
  phase : Nat

def pushRow3 (ps : ByteArray) (v : Nat) : ByteArray :=
  ((ps.push (v % 256).toUInt8).push ((v / 256) % 256).toUInt8).push (v / 65536).toUInt8

/-- Parse the info text: one line per entry, `t r0,r1,…,r(K-1)` (decimal claim, hex rows). -/
def parseInfoTab3 (K : Nat) (s : String) : InfoTab3 :=
  let st := String.foldl (fun (st : InfoParse3) c =>
      if c = ' ' then { st with ts := st.ts.push st.cur.toUInt8, cur := 0, phase := 1 }
      else if c = ',' then { st with ps := pushRow3 st.ps st.cur, cur := 0 }
      else if c = '\n' then
        if st.phase = 1 then { st with ps := pushRow3 st.ps st.cur, cur := 0, phase := 0 }
        else st
      else if st.phase = 0 then { st with cur := st.cur * 10 + (c.toNat - '0'.toNat) }
      else { st with cur := st.cur * 16 + hexDigit c })
    ⟨ByteArray.empty, ByteArray.empty, 0, 0⟩ s
  ⟨K, st.ts, st.ps⟩

end NoisyTournament.LB.GCert
