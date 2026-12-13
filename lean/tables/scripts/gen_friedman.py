#!/usr/bin/env python3
"""Generate NoisyTournaments/Friedman.lean: Friedman's published tables, all 118 entries exactly optimal."""
import argparse
import re
from fractions import Fraction
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
project = Path(__file__).resolve().parent.parent
repository = project.parent.parent
parser.add_argument('--ranking-results', type=Path, default=repository / 'computation/ranking_dp/results/friedman_compare.txt')
parser.add_argument('--winner-values', type=Path, default=repository / 'computation/winner_dp/data/friedman_W.txt')
parser.add_argument('--out', type=Path, default=project / 'NoisyTournaments/Friedman.lean')
args = parser.parse_args()
fr = {}
for line in args.ranking_results.read_text().splitlines():
    m = re.match(r'K=(\d+) N=(\d+)\s+opt=\S+\s+friedman=(\S+)', line)
    if m: fr[('R', int(m[1]), int(m[2]))] = Fraction(m[3])
for line in args.winner_values.read_text().splitlines():
    if line.startswith('#') or not line.strip(): continue
    k, n, v = line.split(); fr[('W', int(k), int(n))] = Fraction(v)
R = sorted(k for k in fr if k[0] == 'R'); W = sorted(k for k in fr if k[0] == 'W')
assert len(R) == 40 and len(W) == 78
imports = ["NoisyTournaments.Tables.R%d" % K for K in range(2, 7)] + ["NoisyTournaments.Tables.W%d" % K for K in range(2, 5)]
imports += ["NoisyTournaments.Tables.W%dz" % K for K in range(2, 8)] + ["NoisyTournaments.Tables.W%d" % K for K in range(5, 8)]
L = ["\n".join("import " + m for m in imports), "",
     "/-! Friedman's published best-known values (Math Magic, Feb 2020): all 118 are the exact optima. -/", "",
     "namespace NoisyTournament.Tables", ""]
def lst(keys):
    return "[" + ",\n  ".join(f"({k[1]}, {k[2]}, ({fr[k].numerator} / {fr[k].denominator} : ℚ))" for k in keys) + "]"
L.append("/-- Friedman's ranking table: (K, N, value), K = 2..6, N = 0..7. -/")
L.append("def friedmanR : List (ℕ × ℕ × ℚ) :=\n  " + lst(R) + "\n")
L.append("/-- Friedman's winner table: (K, N, value), K = 2..7, N = 0..12. -/")
L.append("def friedmanW : List (ℕ × ℕ × ℚ) :=\n  " + lst(W) + "\n")
for tag, keys, opt in [('R', R, 'IsOptimalR'), ('W', W, 'IsOptimalW')]:
    pats = " | ".join(["rfl"] * len(keys))
    exs = ", ".join(f"opt{tag}_{k[1]}_{k[2]}" for k in keys)
    L.append(f"""/-- Every entry of Friedman's {tag} table is the exact optimum (p = 2/3, horizon exactly N). -/
theorem friedman{tag}_exact : ∀ e ∈ friedman{tag}, {opt} (2 / 3 : ℚ) e.1 e.2.1 e.2.2 := by
  intro e he
  simp only [friedman{tag}, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {pats}
  exacts [{exs}]
""")
L.append("theorem friedman_count : friedmanR.length + friedmanW.length = 118 := by decide\n")
L.append("end NoisyTournament.Tables\n")
args.out.write_text("\n".join(L))
print("ok")
