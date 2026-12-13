import LBCore.Checker
open NoisyTournament.LB.GCert

/-- Runs the verified checkers (same functions as in the Lean proofs) on certificate files.
Usage: checkcert pos|neg K T file -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [kind, k, t, f] =>
    let s ← IO.FS.readFile f
    let K := k.toNat!
    let T := t.toNat!
    let t0 ← IO.monoMsNow
    let ok := if kind == "pos" then checkPos K T (parsePos s) else if kind == "negs" then checkNegS K T s else checkNeg K T (parseNeg s)
    let t1 ← IO.monoMsNow
    IO.println s!"{kind} K={K} T={T} {f}: {ok} ({t1 - t0} ms)"
    return (if ok then 0 else 1)
  | _ => IO.println "usage: checkcert pos|neg K T file"; return 2
