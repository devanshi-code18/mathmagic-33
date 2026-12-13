#!/bin/sh
# Q2 reproduction. Kernel results need no data.
set -e
lake exe cache get
lake build Q2.Pendant Q2.PSplit
lake env lean Q2/Axioms.lean   # needs the g16h certificate (artifact) unpacked under certs/q2/g16h, or regenerate:
# g++ -O3 -march=native -std=c++17 -pthread -o ppos tools/q2/ppos.cpp
# r=$(python3 -c "import sys; sys.argv=['x']; exec(open('tools/q2/fam.py').read().split('fam=sys.argv')[0]); exec(open('tools/q2/fam.py').read().split('print(n, r)')[1]); print(heap(16)[1])")
# POSMODE=1 REUSE=1 ./ppos 16 23 28 32 "$r" h16      # heap H_16, claim f >= 28
# python3 tools/q2/mkopen.py 16 h16.pos h16.rootperm g16_heap.pos   # root claim 43 at the antichain
# python3 tools/q2/mkpsplit.py g16_heap.pos g16h 24 && lake build Q2.Data.g16h.Main
