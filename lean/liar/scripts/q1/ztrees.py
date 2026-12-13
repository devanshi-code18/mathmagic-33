import sys
sys.path.insert(0,'/tmp/q1')
from zgen import subdiagrams, tree_str, depth
shapes=[tuple(map(int,l.split(','))) for l in open(sys.argv[1]).read().split()]
with open(sys.argv[2],'w') as f:
    for l in sorted(shapes):
        cands=tuple(subdiagrams(l))
        f.write(','.join(map(str,l))+':'+tree_str(cands,l).replace('Q','Q,').replace('L','L,')+'\n')
print(len(shapes), max(depth(l) for l in shapes))
