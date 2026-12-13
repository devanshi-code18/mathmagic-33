import P3Core.Split

/-! Info table (claim and poset of every entry, in order) of the split refutation certificate for
`g(16) ≥ 44` (10934351 entries). Untrusted data: every part checks its entries against it. -/

namespace NoisyTournament.LB.GCert

def infoG16 : String := include_str "../../../certs/split/g16.info"

def tabG16 : InfoTab := parseInfoTab 16 infoG16

/-- Root entry: claim 44, empty poset (compiled evaluation). -/
theorem g16_split_head : splitHeadOK 16 44 tabG16.look 10934351 = true := by native_decide

end NoisyTournament.LB.GCert
