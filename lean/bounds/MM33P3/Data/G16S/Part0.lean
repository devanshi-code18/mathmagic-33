import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 0 of 40: entries 0 … 58499. -/
def certG16p0 : String := include_str "../../../certs/split/g16.part0.neg"

/-- Part 0 is accepted (compiled evaluation). -/
theorem g16_part_0 : partOK 16 tabG16.look 10934351 certG16p0 0 58500 = true := by native_decide

end NoisyTournament.LB.GCert
