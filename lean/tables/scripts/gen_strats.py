#!/usr/bin/env python3
"""Generate explicit-strategy theorem files. gen_strats.py OBJ K LO HI valsfile out.lean"""
import sys
from fractions import Fraction
from math import factorial
obj, K, lo, hi, valsf, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
vals = {}
for line in open(valsf):
    p = line.split()
    if len(p) == 4 and p[0] == obj and int(p[1]) == K: vals[int(p[2])] = int(p[3])
Ns = list(range(lo, hi + 1))
assert all(n in vals for n in Ns)
name = f"{obj}{K}"
if obj == 'W':
    tdef = f"buildTablesPar {K} 1 (phiFast {K} (groupsW {K})) {[n for n in Ns if n >= 1]}"
    chk, ext, succ, thm = 'checkStratsW', 'extractW', 'successW', 'successW_extract'
else:
    tdef = f"buildTablesPar {K} 0 (leafRFast (aboveTable {K})) {Ns}"
    chk, ext, succ, thm = 'checkStratsR', 'extractR', 'successR', 'successR_extract'
vl = '[' + ', '.join(f"({n}, {vals[n]})" for n in Ns) + ']'
L = ["import NoisyTournaments.Extract\n",
     f"/-! Explicit optimal strategies, objective {obj}, K = {K}, N = {lo}..{hi}: each strategy is read off\nthe tables by `{ext}` and its success probability is computed exactly (native evaluation). -/\n",
     "namespace NoisyTournament.Strategies\n\nopen NoisyTournament NoisyTournament.Impl\n",
     f"/-- Tables used for extraction. -/\ndef tables{name} : Tables := {tdef}\n",
     f"def svals{name} : List (ℕ × ℕ) := {vl}\n",
     f"/-- Exact values of the extracted strategies (native evaluation). -/\ntheorem check{name} : {chk} {K} (by norm_num) tables{name} svals{name} = true := by native_decide\n"]
for n in Ns:
    P = Fraction(vals[n], factorial(K) * 3**n)
    L.append(f"""/-- Explicit strategy for {obj}({K},{n}); success probability {P}. -/
theorem strat{obj}_{K}_{n} : {succ} (2 / 3 : ℚ) ({ext} {K} (by norm_num) tables{name} {n}) = {P.numerator} / {P.denominator} := by
  rw [{thm} (by norm_num) tables{name} svals{name} check{name} ({n}, {vals[n]}) (by simp [svals{name}])]
  norm_num [Nat.factorial]
""")
L.append("end NoisyTournament.Strategies\n")
open(out, 'w').write('\n'.join(L))
print("wrote", out)
