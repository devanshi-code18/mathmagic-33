import LBCore.Checker
open NoisyTournament.LB.GCert

def main (args : List String) : IO UInt32 := do
  let f := args.head!
  let K := args[1]!.toNat!
  let s ← IO.FS.readFile f
  let lines := ((s.splitOn "\n").drop 1).take (args[2]!.toNat!)
  let ents := lines.filterMap parseNLine
  let ps : List (Array Nat) := ents.flatMap fun e => e.up :: (e.items.filterMap fun
    | .cnt a b => some (closureAdd K e.up a b) | _ => none)
  IO.println s!"{ps.length} posets"
  let t0 ← IO.monoMsNow
  let s1 := ps.foldl (fun acc p => acc + countM K p) 0
  IO.println s!"countM sum {s1}"
  let t1 ← IO.monoMsNow
  let s2 := ps.foldl (fun acc p => acc + countA K p) 0
  IO.println s!"countA sum {s2}"
  let t2 ← IO.monoMsNow
  IO.println s!"countM {t1 - t0} ms, countA {t2 - t1} ms"
  return 0
