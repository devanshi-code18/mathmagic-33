import LBCore.Checker
open NoisyTournament.LB.GCert

/-- countA vs countM on the cnt items of sampled negative-certificate lines. Usage: cntbench K file mode -/
def popc (n : Nat) : Nat := (List.range 32).foldl (fun a i => if n.testBit i then a + 1 else a) 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [k, f, mode, th] =>
    let K := k.toNat!
    let thr := th.toNat!
    let s ← IO.FS.readFile f
    let lines := (s.splitOn "\n").filter (· ≠ "")
    let ents := lines.filterMap parseNLine
    IO.println s!"{ents.length} entries"
    let t0 ← IO.monoMsNow
    let mut tot := 0
    let mut nc := 0
    for e in ents do
      for it in e.items do
        match it with
        | .cnt a b =>
          let up' := closureAdd K e.up a b
          let rels := up'.foldl (fun acc r => acc + popc r) 0
          let c := if mode == "A" then countA K up' else if mode == "M" then countM K up'
            else (if rels ≥ thr then countM K up' else countA K up')
          tot := tot + c % 1000
          nc := nc + 1
        | _ => pure ()
    let t1 ← IO.monoMsNow
    IO.println s!"mode {mode} thr {thr}: {nc} counts, checksum {tot}, {t1 - t0} ms"
    return 0
  | _ => return 2
