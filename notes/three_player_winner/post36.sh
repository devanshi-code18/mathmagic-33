#!/bin/bash
set -e
python3 mainbps.py 36 | tail -6 > post36.txt
python3 - >> post36.txt <<'PY'
from pwio import load, toPW
from math import comb
import flint
D = load(36)
bps = {N: set(b.key for b in toPW(D['F'][((0,0,0), N)]).bps) for N in range(37)}
print('inclusion N<=36:', all(bps[N-2] <= bps[N] for N in range(2, 37)))
print('p=2/3 breakpoint N:', [N for N in range(37) if ('x + (-2)', 0) in bps[N]])
for k in range(0, 10):
    d = (k+3, 0, 1); r = 2*k+6
    if (d, r) not in D['ARG']: continue
    P = flint.fmpz_poly([-(k+4)] + [-(comb(k+4+j, j+1) - 1) for j in range(1, k+2)] + [1])
    print('family1 k=%d' % k, any(hi is not None and hi[0] == str(P) for lo, hi, S in D['ARG'][(d, r)]))
print('AC at (1,0,0) r<=35:', all(all(1 in S for lo,hi,S in D['ARG'][((1,0,0), r)]) for r in range(1, 36)))
print('AB at chain r<=34:', all(all(0 in S for lo,hi,S in D['ARG'][((1,0,1), r)]) for r in range(1, 35)))
with open('mainline_pieces_R36.txt','w') as f:
    f.write('# P_W(3,N) = F_N(x)/(6 (1+x)^N), x = p/q. Pieces "poly | breakpoint | poly ..." ascending on (1,inf); poly = coefficients, constant first.\n')
    for N in range(37):
        h = toPW(D['F'][((0,0,0), N)])
        parts = [str([int(c) for c in h.polys[0].coeffs()])]
        for b, p in zip(h.bps, h.polys[1:]):
            parts.append(f"| {b} |"); parts.append(str([int(c) for c in p.coeffs()]))
        f.write(f"N={N} pieces={len(h.polys)}: " + ' '.join(parts) + '\n')
PY
grep pieces w3pw_R36.log | awk '{print $2":"$NF}' | tr '\n' ' ' >> post36.txt
python3 export_atlas.py 36
python3 verify_pw.py 36 15 > verify_pw_R36.log 2>&1
python3 verify_arg.py 36 15 150 > verify_arg_R36.log 2>&1
python3 l2test.py 36 3 > l2test_R36_r3.log 2>&1
python3 monotone.py 36 > monotone_R36.log 2>&1
echo POSTDONE
