import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 37 of 40: entries 9210500 … 9701999. -/
def certG16p37 : String := include_str "../../../certs/split/g16.part37.neg"

/-- Part 37 is accepted (compiled evaluation). -/
theorem g16_part_37 : partOK 16 tabG16.look 10934351 certG16p37 9210500 491500 = true := by native_decide

end NoisyTournament.LB.GCert
