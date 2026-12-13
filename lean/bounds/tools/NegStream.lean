import LBCore.Checker
open NoisyTournament.LB.GCert

/-- Progress-reporting driver for the streaming negative check (same per-entry function `nEntOK'`
as `checkNegS`). Usage: negstream K T file -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [k, t, f] =>
    let K := k.toNat!
    let T := t.toNat!
    let t0 ← IO.monoMsNow
    let s ← IO.FS.readFile f
    let lines := negLines s
    let mt := negInfo lines
    let t1 ← IO.monoMsNow
    IO.println s!"parsed {mt.size} entries in {t1 - t0} ms"
    (← IO.getStdout).flush
    let head := decide (0 < mt.size) && decide ((mt.getD 0 default).1 = T) &&
      rootOK K (mt.getD 0 default).2
    IO.println s!"root ok: {head}"
    let mut i := 0
    let mut ok := head
    for l in lines do
      if !(lineOK K mt l) then
        IO.println s!"FAIL at line {i}"
        ok := false
        break
      i := i + 1
      if i % 200000 == 0 then
        let tn ← IO.monoMsNow
        IO.println s!"{i} entries checked, {tn - t1} ms"
        (← IO.getStdout).flush
    let t2 ← IO.monoMsNow
    IO.println s!"negstream K={K} T={T}: {ok} ({i} lines, {t2 - t0} ms)"
    return (if ok then 0 else 1)
  | _ => IO.println "usage: negstream K T file"; return 2
