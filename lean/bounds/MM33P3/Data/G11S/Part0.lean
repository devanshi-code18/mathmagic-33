import P3Core.Split
import MM33P3.Data.G11S.Info

namespace NoisyTournament.LB.GCert

/-- Part 0 of 3: entries 0 … 1031. -/
def certG11p0 : String := include_str "../../../certs/split/g11.part0.neg"

/-- Part 0 is accepted (compiled evaluation). -/
theorem g11_part_0 : partOK 11 tabG11.look 3096 certG11p0 0 1032 = true := by native_decide

end NoisyTournament.LB.GCert
