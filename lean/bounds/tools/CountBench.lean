import LBCore.Checker
open NoisyTournament.LB.GCert

def main (args : List String) : IO UInt32 := do
  let K := (args.headD "14").toNat!
  let up : Array Nat := Array.replicate K 0
  let t0 ← IO.monoMsNow
  let c := countA K up
  let t1 ← IO.monoMsNow
  IO.println s!"countA antichain {K}: {c} in {t1 - t0} ms"
  let c2 := countM K up
  let t2 ← IO.monoMsNow
  IO.println s!"countM antichain {K}: {c2} in {t2 - t1} ms"
  -- chain-ish: closure of a few edges
  let up2 := closureAdd K (closureAdd K up 0 1) 2 3
  let mut tot := 0
  for _ in [0:100] do
    tot := tot + countA K up2
  let t3 ← IO.monoMsNow
  IO.println s!"100x countA (2 relations): {tot} in {t3 - t2} ms"
  let mut tot2 := 0
  for i in [0:100] do
    tot2 := tot2 + (closureAdd K up2 (i % K) ((i+1) % K)).size
  let t4 ← IO.monoMsNow
  IO.println s!"100x closureAdd: {tot2} in {t4 - t3} ms"
  return 0
