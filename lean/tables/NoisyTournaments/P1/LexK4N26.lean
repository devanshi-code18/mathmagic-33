import NoisyTournaments.P1.LexChecker

/-! Native evaluation: lexicographic optimum at the root, K = 4, N = 26, `p = 9/10` then `p = 2/3`. -/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- Lexicographic optimum at the root, K = 4, N = 26: maximise the value at `p = 9/10`, then at
`p = 2/3`. -/
theorem lexDP_K4_N26_910_23 :
    lexDP (K := 4) (9, 1) (2, 1) 26 (fun _ _ => 0) = toLex (2396967515209476977582551104, 28877516439552) := by
  have h := lverify_sound (K := 4) (9, 1) (2, 1) (by norm_num) (base := 0) (canonFn_spec 4)
    (lleaf_spec (9, 1) (2, 1))
    (T := lbuild 4 9 2 0 (lleaf 9 1 2 1 (lexTable 4)) [(26, zeroSt 4)])
    (vals := [(26, zeroSt 4, (2396967515209476977582551104, 28877516439552))]) (by native_decide)
  have := h _ (List.mem_singleton_self _) (by simp [zeroSt])
  rwa [toNet_zeroSt] at this

end NoisyTournament.P1.Results
