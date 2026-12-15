module

public import G17M.Data.G11m.Main
public import G17M.PosetSum

/-! K = 11 validation of the module pipeline: the assembly theorem combined with a lemma (L4) of the
module copies, about LB's `gNR`. -/

namespace NoisyTournament.LB.G17

public theorem g11m_final : gNR 11 < 25 ∧ gNR 10 + Nat.log 2 11 ≤ gNR 11 :=
  ⟨g11m_lt, P3.G17.gNR_succ_ge 10⟩

end NoisyTournament.LB.G17
