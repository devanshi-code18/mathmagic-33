#!/usr/bin/env python3
"""Generate a compact-checker table module.
gen_ctables.py OBJ K b roots(comma) newN(lo-hi or comma) valsfile out.lean [sb] [G] [chunk] [par]
roots: the root horizons of the forward pass (one parity is enough: every same-parity N <= max is
checked on the way up). newN: the N values to state as theorems."""
import sys
from fractions import Fraction
from math import factorial
obj, K, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
roots = [int(x) for x in sys.argv[4].split(',')]
spec = sys.argv[5]
if '-' in spec:
    lo, hi = map(int, spec.split('-')); Ns = list(range(lo, hi + 1))
else:
    Ns = [int(x) for x in spec.split(',')]
valsf, out = sys.argv[6], sys.argv[7]
sb = int(sys.argv[8]) if len(sys.argv) > 8 else 16
G = int(sys.argv[9]) if len(sys.argv) > 9 else 64
chunk = int(sys.argv[10]) if len(sys.argv) > 10 else 8192
par = int(sys.argv[11]) if len(sys.argv) > 11 else 1024
vals = {}
for line in open(valsf):
    p = line.split()
    if len(p) == 4 and p[0] == obj and int(p[1]) == K: vals[int(p[2])] = int(p[3])
assert all(n in vals for n in Ns), [n for n in Ns if n not in vals]
alpha = 'Equiv.Perm (Fin %d)' % K if obj == 'R' else 'Fin %d' % K
corr = 'RankCorrect' if obj == 'R' else 'WinnerCorrect'
inv = 'hDP_relabel_R' if obj == 'R' else 'hDP_relabel_W'
leaf = 'phiFast %d (groupsW %d)' % (K, K) if obj == 'W' else 'phiRFast %d (aboveTable %d)' % (K, K)
hb = '(phiFast_spec %d (by norm_num))' % K if obj == 'W' else '(phiRFast_spec %d (by norm_num))' % K
canon = f'(canonSig {K} {b} 720)'
ckey = f'(canonKeySig {K} {b} 720)'
cspec = f'(canonSig_spec {K} {b} 720)'
lo, hi = min(Ns), max(Ns)
name = f"{obj}{K}_{lo}_{hi}" + ('' if Ns == list(range(lo, hi + 1)) else 'p%d' % (Ns[0] % 2))
rl = '[' + ', '.join(map(str, roots)) + ']'
vl = '[' + ', '.join(f"({n}, {vals[n]})" for n in Ns) + ']'
L = []
L.append("import NoisyTournaments.P4.CChecker\n")
L.append(f"/-! Verified table (compact checker): objective {obj}, K = {K}, N ∈ {Ns} (p = 2/3, native evaluation). -/\n")
L.append("namespace NoisyTournament.P4.CTab\n\nopen NoisyTournament NoisyTournament.Impl\n")
L.append(f"/-- Root values `(N, hDP N 0)`. -/\ndef vals{name} : List (ℕ × ℕ) := {vl}\n")
L.append(f"""/-- Key levels of the forward pass (untrusted), roots {rl}. -/
def levels{name} : List KeyLevel := buildKeyLevels {K} {b} 1 {G} {chunk} (fun _ => {sb}) {ckey} {rl}

/-- Native evaluation of the compact checker. -/
theorem check{name} :
    verifyRootsC {K} {b} 1 ({leaf}) {canon} {par} levels{name} vals{name} = true := by
  native_decide

/-- Table check: every listed `hDP` value is exact. -/
theorem hDP_{name} : ∀ nv ∈ vals{name},
    hDP (α := {alpha}) {corr} nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsC_sound (K := {K}) {corr} {cspec} {inv} (by norm_num) (by norm_num) {hb} check{name}
""")
opt = 'IsOptimalR' if obj == 'R' else 'IsOptimalW'
for n in Ns:
    P = Fraction(vals[n], factorial(K) * 3**n)
    L.append(f"""/-- {obj}({K},{n}) = {P} ≈ {float(P):.9f}. -/
theorem opt{obj}_{K}_{n} : {opt} (2 / 3 : ℚ) {K} {n} ({P.numerator} / {P.denominator} : ℚ) := by
  unfold {opt}
  have h := isOptimal_hDP (F := ℚ) (α := {alpha}) {corr} (by norm_num) {n}
  rw [hDP_{name} ({n}, {vals[n]}) (by simp [vals{name}])] at h
  convert h using 1
  norm_num [Nat.factorial]
""")
L.append("end NoisyTournament.P4.CTab\n")
open(out, 'w').write('\n'.join(L))
print("wrote", out, name)
