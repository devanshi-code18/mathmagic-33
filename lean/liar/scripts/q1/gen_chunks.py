#!/usr/bin/env python3
"""Generate the chunked Lean modules for the liar checks and register them in lakefile.toml.

Usage: gen_chunks.py <liar project dir> <family> ...
Families:
  one12    liarNumber 12 1 = 42 ∧ sortingNumber 12 = 30   (132 chunks, needs liarone/zl12.txt)
  two10    liarNumber 10 2 = 42                            (90 chunks, needs liarone/zl10all.txt)
  three9   liarNumber 9 3 = 46                             (72 chunks, uses LiarTwo9Data)
"""
import sys, os

def chunk_file(imports, thm, stmt):
    return '\n'.join(imports) + f'''

namespace MM33LC.LiarOne
open Exec

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem {thm} : {stmt} := by
  native_decide

end MM33LC.LiarOne
'''

def cases_block(K, name_of):
    lines = ['  intro a ha b hb hab', '  interval_cases a']
    for a in range(K):
        lines.append('  · interval_cases b')
        for b in range(K):
            lines.append('    · exact absurd rfl hab' if a == b else f'    · exact {name_of(a, b)}')
    return lines

def register(proj, mods):
    p = os.path.join(proj, 'lakefile.toml')
    s = open(p).read()
    anchor = '"MM33LC.SortTwelve"'
    assert anchor in s, 'SortTwelve not registered'
    new = [m for m in mods if f'"{m}"' not in s]
    if new:
        s = s.replace(anchor, anchor + ''.join(f', "{m}"' for m in new), 1)
        open(p, 'w').write(s)

def gen(proj, fam):
    base = os.path.join(proj, 'MM33LC')
    mods = []
    if fam == 'one12':
        K, n, f, table = 12, 10, 42, 'table12'
        open(os.path.join(base, 'LiarOne12Data.lean'), 'w').write('''import MM33LCEval.LiarOneExec

/-! Board decision-tree table for the twelve-player one-lie check (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table12 : Table := buildTable (include_str "liarone/zl12.txt")

end MM33LC.LiarOne
''')
        mods.append('MM33LC.LiarOne12Data')
        nm = lambda a, b: f'check12_{a}_{b}'
        for a in range(K):
            for b in range(K):
                if a == b: continue
                m = f'LiarOne12c_{a}_{b}'
                open(os.path.join(base, m + '.lean'), 'w').write(chunk_file(
                    ['import MM33LC.LiarOne12Data', 'import MM33LC.LiarOneStream'], nm(a, b),
                    f'checkPrefix {f} (strategy {n} {table}) [{a}, {b}] = true'))
                mods.append('MM33LC.' + m)
        imports = [f'import MM33LC.LiarOne12c_{a}_{b}' for a in range(K) for b in range(K) if a != b]
        body = imports + ['import MM33LC.SortTwelve', '',
            '/-! One lie, 12 players: liarNumber 12 1 = 12 + sortingNumber 12 = 42. The upper bound is',
            'split by the ranks of players 0 and 1 into 132 compiled evaluations; the lower bound',
            'S(12) ≥ 30 is `SortLower.sortingNumber_twelve_ge`. -/',
            'namespace MM33LC.LiarOne', 'open Exec', '',
            f'theorem liar_twelve_one_upper : NoisyTournament.liarNumber 12 1 ≤ {f} := by',
            f'  apply liar_one_of_prefix2_checks (n := {n}) (t := strategy {n} {table})'] + cases_block(K, nm) + [
            '', '/-- Exact one-lie liar number and noiseless sorting number for 12 players. -/',
            'theorem liar_twelve_one_eq :',
            '    NoisyTournament.liarNumber 12 1 = 42 ∧ NoisyTournament.sortingNumber 12 = 30 := by',
            '  have hl := Bridge.liar_lower 12 1 (by decide)',
            '  have hu := liar_twelve_one_upper',
            '  have hs := SortLower.sortingNumber_twelve_ge',
            '  omega', '', 'end MM33LC.LiarOne', '']
        open(os.path.join(base, 'LiarOne12.lean'), 'w').write('\n'.join(body))
        mods.append('MM33LC.LiarOne12')
    elif fam in ('two10', 'three9'):
        if fam == 'two10':
            K, n, e, f, table, data, tag, word, sd = 10, 8, 2, 42, 'table10all', 'LiarTwo10Data', 'Two10', 'ten_two', 21
            open(os.path.join(base, 'LiarTwo10Data.lean'), 'w').write('''import MM33LCEval.BoardExec

/-! Ferrers-board decision trees for every board shape on ten players (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table10all : Table := buildTable (include_str "liarone/zl10all.txt")

end MM33LC.LiarOne
''')
            mods.append('MM33LC.LiarTwo10Data')
        else:
            K, n, e, f, table, data, tag, word, sd = 9, 7, 3, 46, 'table9all', 'LiarTwo9Data', 'Three9', 'nine_three', 18
        nm = lambda a, b: f'check{tag}_{a}_{b}'
        for a in range(K):
            for b in range(K):
                if a == b: continue
                m = f'Liar{tag}c_{a}_{b}'
                open(os.path.join(base, m + '.lean'), 'w').write(chunk_file(
                    [f'import MM33LC.{data}', 'import MM33LC.LiarMany'], nm(a, b),
                    f'checkPrefixE {e} {f} (boardStrategy {n} {table} {f}) [{a}, {b}] = true'))
                mods.append('MM33LC.' + m)
        imports = [f'import MM33LC.Liar{tag}c_{a}_{b}' for a in range(K) for b in range(K) if a != b]
        body = imports + ['import MM33LC.SortCert', '',
            f'/-! {e} lies, {K} players: liarNumber {K} {e} = {e}·{K} + sortingNumber {K} = {f} (board policy,',
            f'every set of at most {e} lie positions, {K*(K-1)} compiled evaluations split by the ranks of players 0, 1). -/',
            'namespace MM33LC.LiarOne', 'open Exec', '',
            f'theorem liar_{word}_upper : NoisyTournament.liarNumber {K} {e} ≤ {f} := by',
            f'  apply liar_of_prefix2_checksE (n := {n}) (t := boardStrategy {n} {table} {f})'] + cases_block(K, nm) + [
            '', f'/-- Exact {e}-lie liar number for {K} players. -/',
            f'theorem liar_{word} : NoisyTournament.liarNumber {K} {e} = {f} := by',
            f'  have hl := Bridge.liar_lower {K} {e} (by decide)',
            f'  have hu := liar_{word}_upper',
            f'  have hs : {sd} < S {K} := depth_lt_S_of_factorial {K} {sd} (by decide)',
            f'  rw [Bridge.shared_sortingNumber_eq (by decide)] at hl',
            '  omega', '', 'end MM33LC.LiarOne', '']
        open(os.path.join(base, f'Liar{tag}.lean'), 'w').write('\n'.join(body))
        mods.append(f'MM33LC.Liar{tag}')
    else:
        raise SystemExit('unknown family ' + fam)
    register(proj, mods)
    print(fam, len(mods), 'modules')

if __name__ == '__main__':
    for fam in sys.argv[2:]:
        gen(sys.argv[1], fam)
