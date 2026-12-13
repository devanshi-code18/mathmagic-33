import Q2.PSplit
import Q2.Data.g16h.Part0
import Q2.Data.g16h.Part1
import Q2.Data.g16h.Part2
import Q2.Data.g16h.Part3
import Q2.Data.g16h.Part4
import Q2.Data.g16h.Part5
import Q2.Data.g16h.Part6
import Q2.Data.g16h.Part7
import Q2.Data.g16h.Part8
import Q2.Data.g16h.Part9
import Q2.Data.g16h.Part10
import Q2.Data.g16h.Part11
import Q2.Data.g16h.Part12
import Q2.Data.g16h.Part13
import Q2.Data.g16h.Part14
import Q2.Data.g16h.Part15
import Q2.Data.g16h.Part16
import Q2.Data.g16h.Part17
import Q2.Data.g16h.Part18
import Q2.Data.g16h.Part19
import Q2.Data.g16h.Part20
import Q2.Data.g16h.Part21
import Q2.Data.g16h.Part22
import Q2.Data.g16h.Part23

namespace NoisyTournament.LB.GCert

theorem g16h_head : pHeadOK 16 43 tabG16h.look 1373610 = true := by native_decide

/-- `43 ≤ g(16)` from the split positive certificate `g16h` (1373610 entries, 24 parts;
soundness `le_gNR_of_psplit`, kernel). -/
theorem g16h_ge : 43 ≤ gNR 16 := by
  refine le_gNR_of_psplit g16h_head [(0, 57234), (57234, 57234), (114468, 57234), (171702, 57234), (228936, 57234), (286170, 57234), (343404, 57234), (400638, 57234), (457872, 57234), (515106, 57234), (572340, 57234), (629574, 57234), (686808, 57234), (744042, 57234), (801276, 57234), (858510, 57234), (915744, 57234), (972978, 57234), (1030212, 57234), (1087446, 57234), (1144680, 57234), (1201914, 57234), (1259148, 57234), (1316382, 57228)] (by decide) ?_
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_0⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_1⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_2⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_3⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_4⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_5⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_6⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_7⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_8⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_9⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_10⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_11⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_12⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_13⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_14⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_15⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_16⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_17⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_18⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_19⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_20⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_21⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_22⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16h_part_23⟩
  nomatch hp

end NoisyTournament.LB.GCert
