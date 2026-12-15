module

public import G17M.Data.G17sh.Main
public import G17M.Data.G17Lower

/-! **g(17) = 47** for LB's `gNR` (`MM33LB/GDef.lean`): the sharded refutation of `g(17) ≥ 48` (`g17sh_lt`) and
`g(17) ≥ 47` (`g17_eq_of`: `g(15) ≥ 39` and L4 twice). -/

namespace NoisyTournament.LB.G17

public theorem g17_eq : gNR 17 = 47 := g17_eq_of g17sh_lt

end NoisyTournament.LB.G17
