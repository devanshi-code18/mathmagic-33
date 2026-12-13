import LBCore.Checker
open NoisyTournament.LB.GCert

namespace Bench
open NoisyTournament.LB.GCert
def nItemOKM (K : Nat) (mt : Array (Nat × Array Nat)) (t : Nat) (up : Array Nat) (e : Nat) :
    NItem → Bool
  | .cnt a b => decide (a < K) && decide (b < K) && decide (a ≠ b) &&
      (let c := countM K (closureAdd K up a b); decide (min c (e - c) < 2 ^ (t - 1)))
  | .ref a b d c perm => decide (a < K) && decide (b < K) && decide (c < mt.size) &&
      decide ((mt.getD c default).1 ≤ t - 1) && permOK K perm &&
      relabelOK K (if d = 0 then closureAdd K up a b else closureAdd K up b a) perm
        (mt.getD c default).2
def nEntOKM (K : Nat) (mt : Array (Nat × Array Nat)) (en : NEnt) : Bool :=
  decide (en.up.size = K) &&
    (if en.isE then decide (countM K en.up < 2 ^ en.t) else
      decide (1 ≤ en.t) && coversOK K en.up en.items &&
        (let e := countM K en.up; en.items.all (nItemOKM K mt en.t en.up e)))
def lineOKM (K : Nat) (mt : Array (Nat × Array Nat)) (l : String) : Bool :=
  match parseNLine l with
  | some e => nEntOKM K mt e
  | none => true
end Bench

/-- Benchmark: streaming negative check with frequent progress lines. Usage: negbench K T file step [countM] -/
def main (args : List String) : IO UInt32 := do
  match args with
  | k :: t :: f :: st :: rest =>
    let K := k.toNat!
    let T := t.toNat!
    let step := st.toNat!
    let t0 ← IO.monoMsNow
    let s ← IO.FS.readFile f
    let lines := negLines s
    let mt := negInfo lines
    let t1 ← IO.monoMsNow
    IO.println s!"parsed {mt.size} entries in {t1 - t0} ms"
    (← IO.getStdout).flush
    let mut i := 0
    let mut ok := true
    let md := (rest.headD "1").toNat!
    let mut j := 0
    for l in lines do
      j := j + 1
      if (j - 1) % md != 0 then continue
      if !(if rest.length > 1 then Bench.lineOKM K mt l else lineOK K mt l) then
        IO.println s!"FAIL at line {i}"
        ok := false
        break
      i := i + 1
      if i % step == 0 then
        let tn ← IO.monoMsNow
        IO.println s!"{i} entries checked, {tn - t1} ms"
        (← IO.getStdout).flush
    let t2 ← IO.monoMsNow
    IO.println s!"done K={K} T={T}: {ok} ({i} lines, {t2 - t0} ms) {rest}"
    return (if ok then 0 else 1)
  | _ => IO.println "usage"; return 2
