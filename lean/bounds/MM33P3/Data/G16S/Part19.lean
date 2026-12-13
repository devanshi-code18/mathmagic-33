import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 19 of 40: entries 3239000 … 3491999. -/
def certG16p19 : String := include_str "../../../certs/split/g16.part19.neg"

/-- Part 19 is accepted (compiled evaluation). -/
theorem g16_part_19 : partOK 16 tabG16.look 10934351 certG16p19 3239000 253000 = true := by native_decide

end NoisyTournament.LB.GCert
