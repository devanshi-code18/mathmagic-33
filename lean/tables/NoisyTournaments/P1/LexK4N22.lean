import NoisyTournaments.P1.LexChecker

/-! Native evaluation: lexicographic optimum at the root, K = 4, N = 22, `p = 9/10` then `p = 2/3`. -/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- Lexicographic optimum at the root, K = 4, N = 22: maximise the value at `p = 9/10`, then at
`p = 2/3`. -/
theorem lexDP_K4_N22_910_23 :
    lexDP (K := 4) (9, 1) (2, 1) 22 (fun _ _ => 0) = toLex (238950382349782239397632, 315558526976) := by
  have h := lverify_sound (K := 4) (9, 1) (2, 1) (by norm_num) (base := 0) (canonFn_spec 4)
    (lleaf_spec (9, 1) (2, 1))
    (T := lbuild 4 9 2 0 (lleaf 9 1 2 1 (lexTable 4)) [(22, zeroSt 4)])
    (vals := [(22, zeroSt 4, (238950382349782239397632, 315558526976))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

end NoisyTournament.P1.Results
