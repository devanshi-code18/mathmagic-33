import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 35 of 40: entries 8320500 … 8748499. -/
def certG16p35 : String := include_str "../../../certs/split/g16.part35.neg"

/-- Part 35 is accepted (compiled evaluation). -/
theorem g16_part_35 : partOK 16 tabG16.look 10934351 certG16p35 8320500 428000 = true := by native_decide

end NoisyTournament.LB.GCert
