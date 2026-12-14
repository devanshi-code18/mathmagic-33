#!/usr/bin/env python3
# json2dat.py K tree.json out.dat : M5/mmr JSON tree ("play":[i,j], "win" = i beats j first) -> P4 preorder .dat
import re, sys
K = int(sys.argv[1]); txt = open(sys.argv[2]).read()
m = re.search(r'"N":(\d+)', txt); N = int(m.group(1))
body = txt[txt.index('"tree":'):]
codes = bytes(28 + int(i) * K + int(j) for i, j in re.findall(r'"play":\[(\d+),(\d+)\]', body))
assert len(codes) == 2 ** N - 1, (len(codes), 2 ** N - 1)
open(sys.argv[3], 'wb').write(codes); print(len(codes), 'bytes')
