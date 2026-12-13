import MM33P3.GCert.Split
import MM33P3.Data.G11S.Part0
import MM33P3.Data.G11S.Part1
import MM33P3.Data.G11S.Part2

namespace NoisyTournament.LB.GCert

/-- `g(11) < 25` from the split refutation certificate (3096 entries, 3 parts, each one
compiled evaluation; soundness `gNR_lt_of_split`, kernel). -/
theorem g11_lt_split : gNR 11 < 25 := by
  refine gNR_lt_of_split g11_split_head [(0, 1032), (1032, 1032), (2064, 1032)] (by decide) ?_
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g11_part_0⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g11_part_1⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g11_part_2⟩
  nomatch hp

end NoisyTournament.LB.GCert
