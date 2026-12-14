#!/usr/bin/env python3
"""Below-volume-bound module for ranking cell (K, N): upper-bound certificate = all states within D games
of the root (D >= 0), or, if a cert file is given, that state set; state volume bound beyond.
gen_ubd.py K N D b par [certfile]
Env VBH=1: histogram volume bound (`vbHist`, P4/HistVB.lean; no K!-order table, needed for K >= 10);
  the last-game evaluator stays `phiRFast K (aboveTable K)` behind a lambda (never evaluated when the
  certificate has no state with r <= 2). VBH=2: also the histogram last-game value (`phiRHist`).
Env CANON=IR: individualisation-refinement canonical form (`canonIR`, budget 100000 leaves) instead of
  the signature canon (needed for K = 10 certificates with shallow symmetric states).
Env SUFFIX=<s>: module name R<K>_<N><s>."""
import os
import sys
from fractions import Fraction
from math import comb, factorial
K, N, D, b, par = map(int, sys.argv[1:6])
cert = sys.argv[6] if len(sys.argv) > 6 else None
def topsum_int(c, N, m):
    s = 0; rem = m
    for j in range(N + 1):
        t = min(c * comb(N, j), rem); s += t * 2 ** (N - j); rem -= t
    return s
vb = topsum_int(factorial(K), N, 2 ** N)
P = Fraction(vb, factorial(K) * 3 ** N)
hist = os.environ.get("VBH") in ("1", "2")
hphi = os.environ.get("VBH") == "2"
sfx = os.environ.get("SUFFIX", "")
name = f"R{K}_{N}" + sfx
src = f'''import NoisyTournaments.P4.UBChecker

/-! Ranking, K = {K}, N = {N}: every strategy is strictly below the volume bound (upper-bound
certificate, native evaluation). -/

namespace NoisyTournament.P4.UBD

open NoisyTournament NoisyTournament.Impl

def tbl{name} : List (Array ℕ) := aboveTable {K}
def bt{name} : Array (Array ℕ) := binomTable {N}
def emptyKL{name} : KeyLevel := {{ keys := #[], offs := #[], sb := 0 }}

{{LEVELS}}

/-- Native evaluation: the root upper bound is at most `VB - 1`. -/
theorem check{name} :
    verifyU {K} {b} (canonSig {K} {b} 720) (phiRFast {K} (aboveTable {K}))
      (vbNat (aboveTable {K}) (binomTable {N})) {par} levels{name} [({N}, {vb - 1})] = true := by
  native_decide

theorem hub{name} : hDP (α := Equiv.Perm (Fin {K})) RankCorrect {N} (fun _ _ => 0) ≤ {vb - 1} :=
  verifyU_sound (K := {K}) (canonSig_spec {K} {b} 720) (phiRFast_spec {K} (by norm_num))
    (fun r a ha hd => vbNat_ge (by norm_num) {N} r a ha hd) (by norm_num) (by norm_num) check{name}
    ({N}, {vb - 1}) (by simp)

/-- The volume bound at R({K},{N}) is `{vb}/({K}! 3^{N})` = {P} (kernel). -/
theorem vb{name} : (((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N})
    = (({vb} : ℕ) : ℚ) / (((Nat.factorial {K}) : ℕ) * 3 ^ {N} : ℚ) :=
  vbR_value (by decide)

/-- **Strictly below the volume bound at R({K},{N})**: every horizon-{N} ranking strategy has success
`< (1/{K}!) topSum(2/3, {K}!, {N}, 2^{N})`. -/
theorem belowVB_R_{K}_{N}{sfx} : ∀ t : Strategy {K} (Equiv.Perm (Fin {K})) {N},
    successR (2 / 3 : ℚ) t
      < (((Nat.factorial {K}) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial {K}) {N} (2 ^ {N}) := by
  intro t
  have h := (isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin {K})) RankCorrect (by norm_num) {N}).1 t
  have hu : (hDP (α := Equiv.Perm (Fin {K})) RankCorrect {N} (fun _ _ => 0) : ℚ) ≤ ({vb - 1} : ℕ) := by
    exact_mod_cast hub{name}
  rw [vb{name}]
  refine lt_of_le_of_lt h ?_
  apply div_lt_div_of_pos_right _ (by positivity)
  calc (hDP (α := Equiv.Perm (Fin {K})) RankCorrect {N} (fun _ _ => 0) : ℚ) ≤ ({vb - 1} : ℕ) := hu
    _ < (({vb} : ℕ) : ℚ) := by norm_num

end NoisyTournament.P4.UBD
'''
if cert:
    lv = f'''/-- Certificate states (`{cert}`, lines `r d_0 .. d_(NP-1)`; untrusted). -/
def cert{name} : String := include_str "../../../{cert}"

def levels{name} : List KeyLevel :=
  certLevels {K} {N} 14 (canonKeySig {K} {b} 720) ({'parseCertFixed' if cert.endswith('.fcert') else 'parseCert'} {K} cert{name})'''
else:
    lv = f'''/-- Certificate: all canonical states within {D} games of the root (untrusted forward pass). -/
def levels{name} : List KeyLevel :=
  List.replicate ({N} - {D} - 2) emptyKL{name} ++
    buildKeyLevels {K} {b} ({N} - {D}) 16 4096 (fun _ => 10) (canonKeySig {K} {b} 720) [{N}]'''
src = src.replace('{LEVELS}', lv)
if hist:
    src = src.replace('import NoisyTournaments.P4.UBChecker', 'import NoisyTournaments.P4.UBChecker\nimport NoisyTournaments.P4.HistVB', 1)
    src = src.replace(f"def tbl{name} : List (Array ℕ) := aboveTable {K}\n", "")
    src = src.replace(f"(canonSig {K} {b} 720) (phiRFast {K} (aboveTable {K}))\n      (vbNat (aboveTable {K}) (binomTable {N}))",
                      f"(canonSig {K} {b} 720) (fun a => phiRFast {K} (aboveTable {K}) a)\n      (vbHist {K} (binomTable {N}))")
    src = src.replace(f"vbNat_ge (by norm_num) {N} r a ha hd", f"vbHist_ge (by norm_num) {N} r a ha hd")
    if hphi:
        src = src.replace('import NoisyTournaments.P4.HistVB', 'import NoisyTournaments.P4.HistPhi', 1)
        src = src.replace(f"(fun a => phiRFast {K} (aboveTable {K}) a)", f"(phiRHist {K})")
        src = src.replace(f"(phiRFast_spec {K} (by norm_num))", f"(phiRHist_spec {K} (by norm_num))")
if os.environ.get("CANON") == "IR":
    src = src.replace('import NoisyTournaments.P4.UBChecker', 'import NoisyTournaments.P4.UBChecker\nimport NoisyTournaments.P4.CanonIR', 1)
    src = src.replace(f"canonSig {K} {b} 720", f"canonIR {K} {b} 100000")
    src = src.replace(f"canonKeySig {K} {b} 720", f"canonKeyIR {K} {b} 100000")
    src = src.replace(f"canonSig_spec {K} {b} 720", f"canonIR_spec {K} {b} 100000")
if cert and cert.endswith('.fcert'):
    src = src.replace('import NoisyTournaments.P4.UBChecker', 'import NoisyTournaments.P4.UBChecker\nimport P4PKernel', 1)
open(f'NoisyTournaments/P4/UBD/{name}.lean', 'w').write(src)
print(name, 'VB', vb, P)
