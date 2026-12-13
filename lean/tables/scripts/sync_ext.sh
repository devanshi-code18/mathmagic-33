#!/usr/bin/env bash
# Copy extension sources from any number of verified runner checkouts. Rebuild
# locally rather than copying Lake build outputs/configuration across checkouts.
set -euo pipefail
if [[ $# == 0 ]]; then
  printf 'usage: %s <runner directory> [<runner directory> ...]\n' "$0" >&2
  exit 2
fi
project=$(cd -- "$(dirname -- "$0")/.." && pwd)
python3 - "$project" "$@" <<'PY'
from pathlib import Path
import re
import shutil
import sys

project = Path(sys.argv[1])
seen = {}
ledger = project / 'ext_ranges.txt'
if ledger.exists():
    for line in ledger.read_text().splitlines():
        match = re.fullmatch(r'([RW]) K=(\d+) N=(\d+)\.\.(\d+).* \(([^()]*)\)', line)
        if match:
            o, k, lo, hi, elapsed = match.groups()
            name = f'{o}{k}_{lo}_{hi}'
            seen[name] = o, int(k), int(lo), int(hi), name, elapsed
for runner in map(Path, sys.argv[2:]):
    for line in (runner / 'logs/ext_summary.txt').read_text().splitlines():
        fields = line.split()
        if len(fields) < 3 or fields[1] != 'OK':
            continue
        name, _, elapsed = fields[:3]
        m = re.fullmatch(r'([RW])(\d+)_(\d+)_(\d+)', name)
        if m is None:
            raise ValueError(f'invalid extension module in {runner}: {name}')
        path = Path('NoisyTournaments/Tables/Ext') / f'{name}.lean'
        shutil.copyfile(runner / path, project / path)
        objective, k, lo, hi = m.groups()
        seen[name] = objective, int(k), int(lo), int(hi), name, elapsed

out = ['# Extension tables verified in Lean (native_decide): objective, K, N range (p = 2/3; exact optimum over all adaptive strategies of horizon exactly N)']
for o, k, lo, hi, name, elapsed in sorted(seen.values()):
    out.append(f'{o} K={k} N={lo}..{hi}  check: NoisyTournament.Tables.Ext.hDP_{name}  entries: NoisyTournament.Tables.Ext.opt{o}_{k}_N  file: NoisyTournaments/Tables/Ext/{name}.lean  ({elapsed})')
(project / 'ext_ranges.txt').write_text('\n'.join(out) + '\n')
PY
