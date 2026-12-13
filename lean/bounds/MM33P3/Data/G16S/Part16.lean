import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 16 of 40: entries 2527500 … 2739999. -/
def certG16p16 : String := include_str "../../../certs/split/g16.part16.neg"

/-- Part 16 is accepted (compiled evaluation). -/
theorem g16_part_16 : partOK 16 tabG16.look 10934351 certG16p16 2527500 212500 = true := by native_decide

end NoisyTournament.LB.GCert
