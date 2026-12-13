#!/usr/bin/env python3
"""Compare axiom records without requiring the same order or line wrapping."""
from pathlib import Path
import argparse
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('recorded', type=Path)
parser.add_argument('actual', type=Path)
parser.add_argument('--core-only', action='store_true', help='compare only the poset and g(11) prefix of the recorded snapshot')
args = parser.parse_args()


def records(path):
    result = {}
    text = path.read_text()
    pattern = r"(?ms)^'(.+?)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)"
    for name, deps in re.findall(pattern, text):
        if name in result:
            raise SystemExit(f'{path}: duplicate record for {name}')
        result[name] = tuple(sorted(s.strip() for s in deps.split(',') if s.strip()))
    if not result:
        raise SystemExit(f'{path}: no #print axioms records')
    return result


recorded = records(args.recorded)
actual = records(args.actual)
if args.core_only:
    names = list(recorded)
    recorded = {name: recorded[name] for name in names[:names.index('NoisyTournament.P3.g14_eq')]}
bad = [name for name, expected in recorded.items() if actual.get(name) != expected]
if bad:
    for name in bad:
        print(f'{name}: expected {recorded[name]}, got {actual.get(name)}')
    raise SystemExit(1)
if args.core_only and actual.keys() != recorded.keys():
    raise SystemExit(f'unexpected core audit lines: {sorted(actual.keys() - recorded.keys())}')
print(f'{len(recorded)} recorded axiom lists match ({len(actual) - len(recorded)} additional lines)')
