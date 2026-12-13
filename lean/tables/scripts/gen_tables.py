#!/usr/bin/env python3
"""Generate Lean table files from computed root values.
gen_tables.py <obj R|W> <K> <Ns spec e.g. 0-7> <vals file> <base> <out.lean>"""
import sys
from fractions import Fraction
from math import factorial
obj, K, rng, valsf, base, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5]), sys.argv[6]
lo, hi = map(int, rng.split('-'))
vals = {}
for line in open(valsf):
    p = line.split()
    if len(p) == 4 and p[0] == obj and int(p[1]) == K: vals[int(p[2])] = int(p[3])
Ns = [n for n in range(lo, hi + 1)]
assert all(n in vals for n in Ns), (obj, K, Ns, sorted(vals))
alpha = 'Equiv.Perm (Fin %d)' % K if obj == 'R' else 'Fin %d' % K
corr = 'RankCorrect' if obj == 'R' else 'WinnerCorrect'
leaf = {('R',0): 'leafRFast (aboveTable %d)' % K, ('W',0): 'fun a => some (leafW %d (rankTable %d) a)' % (K, K), ('W',1): 'phiFast %d (groupsW %d)' % (K, K), ('R',1): 'phiRFast %d (aboveTable %d)' % (K, K)}[(obj, base)]
inv = 'hDP_relabel_R' if obj == 'R' else 'hDP_relabel_W'
hb = {('R',0): '(leafRFast_spec %d)' % K, ('W',0): '(baseW0_spec %d)' % K, ('W',1): '(phiFast_spec %d (by norm_num))' % K, ('R',1): '(phiRFast_spec %d (by norm_num))' % K}[(obj, base)]
nsl = '[' + ', '.join(str(n) for n in Ns) + ']'
name = f"{obj}{K}_{lo}_{hi}"
L = []
L.append(f"import NoisyTournaments.RLastGame\n")
L.append("/-! Verified table: objective %s, K = %d, N = %d..%d (p = 2/3, native evaluation). -/\n" % (obj, K, lo, hi))
L.append("namespace NoisyTournament.Tables\n\nopen NoisyTournament NoisyTournament.Impl\n")
vl = '[' + ', '.join(f"({n}, {vals[n]})" for n in Ns) + ']'
L.append(f"/-- Root values `(N, hDP N 0)`. -/\ndef vals{name} : List (ℕ × ℕ) := {vl}\n")
if base == 0:
    L.append(f"""/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_{name} : ∀ nv ∈ vals{name},
    hDP (α := {alpha}) {corr} nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := {K}) (base := 0) _ (by norm_num) (canonFn_spec {K}) {inv} {hb}
    (T := buildTablesPar {K} 0 ({leaf}) {nsl}) (by native_decide)
""")
else:
    L.append(f"""/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_{name} : ∀ nv ∈ vals{name},
    hDP (α := {alpha}) {corr} nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := {K}) (base := 1) _ (by norm_num) (canonFn_spec {K}) {inv} {hb}
    (T := buildTablesPar {K} 1 ({leaf}) {nsl}) (by native_decide)
""")
opt = 'IsOptimalR' if obj == 'R' else 'IsOptimalW'
for n in Ns:
    P = Fraction(vals[n], factorial(K) * 3**n)
    L.append(f"""/-- {obj}({K},{n}) = {P} ≈ {float(P):.6f}. -/
theorem opt{obj}_{K}_{n} : {opt} (2 / 3 : ℚ) {K} {n} ({P.numerator} / {P.denominator} : ℚ) := by
  unfold {opt}
  have h := isOptimal_hDP (F := ℚ) (α := {alpha}) {corr} (by norm_num) {n}
  rw [hDP_{name} ({n}, {vals[n]}) (by simp [vals{name}])] at h
  convert h using 1
  norm_num [Nat.factorial]
""")
L.append("end NoisyTournament.Tables\n")
open(out, 'w').write('\n'.join(L))
print("wrote", out)
