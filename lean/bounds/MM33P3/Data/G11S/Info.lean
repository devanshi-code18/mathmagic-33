import P3Core.Split

/-! Info table (claim and poset of every entry, in order) of the split refutation certificate for
`g(11) ≥ 25` (3096 entries). Untrusted data: every part checks its entries against it. -/

namespace NoisyTournament.LB.GCert

def infoG11 : String := include_str "../../../certs/split/g11.info"

def tabG11 : InfoTab := parseInfoTab 11 infoG11

/-- Root entry: claim 25, empty poset (compiled evaluation). -/
theorem g11_split_head : splitHeadOK 11 25 tabG11.look 3096 = true := by native_decide

end NoisyTournament.LB.GCert
