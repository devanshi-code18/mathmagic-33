import NoisyTournaments.P4.CChecker
import P4C2Kernel

/-!
# Individualisation-refinement canonicalisation: soundness (agent P4)

`canonIR` relabels through `canonSafe`, so it returns a relabelling of its input whatever the
untrusted search (`heurIR`, `P4C2Kernel`) outputs. Used for K ≥ 10, where the signature canon
(`canonSig`, cap 720) is not canonical on shallow states with large symmetric classes.
-/

namespace NoisyTournament.Impl

lemma canonIR_spec (K b bud : ℕ) (a : St) (ha : a.size = K * K) :
    (canonIR K b bud a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canonIR K b bud a) = relabel π (toNet K a) :=
  canonSafe_spec K _ a ha

end NoisyTournament.Impl
