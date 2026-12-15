module

public import G17M.Check
meta import G17MCore.Checker

/-! `39 ≤ g(15)` in the module chain: T4's positive certificate for K = 15 (`gsearch 15 25 -1`, sha256 83c1dfda…,
`certs/g15.pos`, private), checked by the module copy of LB's verified `checkPos`. -/

namespace NoisyTournament.LB.G17

def certG15posM : String := include_str "../../certs/g15.pos"

theorem g15_pos_checkM : checkPos 15 39 (parsePos certG15posM) = true := by native_decide

public theorem g15_geM : 39 ≤ gNR 15 := le_gNR_of_checkPos g15_pos_checkM

end NoisyTournament.LB.G17
