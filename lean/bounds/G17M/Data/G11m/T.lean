module

public import G17M.AllPairs

/-! Top table of the sharded refutation `g11m`: claim and poset of every top entry (162 entries).
Shard theorems are stated about these entries. -/

namespace NoisyTournament.LB.G17

@[expose] public def g11mTinfo : String := include_str "../../../certs/g11m/top.info"
@[expose] public def g11mTtab : InfoTab3 := parseInfoTab3 11 g11mTinfo

end NoisyTournament.LB.G17
