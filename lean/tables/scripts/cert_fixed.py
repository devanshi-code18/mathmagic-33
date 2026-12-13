#!/usr/bin/env python3
"""Convert lines `r d_0 .. d_(NP-1)` to the fixed-width certificate format (see P4PKernel.lean)."""
import sys
out = bytearray()
for line in open(sys.argv[1]):
    p = line.split()
    if not p: continue
    r = int(p[0]); assert 0 <= r < 79
    out.append(48 + r)
    for x in p[1:]:
        v = int(x); assert -32 <= v <= 47
        out.append(80 + v)
open(sys.argv[2], 'wb').write(bytes(out))
print(len(out))
