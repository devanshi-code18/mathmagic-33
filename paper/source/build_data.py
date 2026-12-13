import json, re, glob
from fractions import Fraction as F
R, W = {}, {}
def add(d, obj, K, N, v, who):
    v = F(v); key = (K, N)
    if key in d and d[key][0] != v: print("CONFLICT", obj, K, N, d[key][0], v, who)
    d.setdefault(key, [v, set()])[1].add(who)
for f in sorted(glob.glob('/tmp/mm/m1/results/R_K*.tsv')):
    for line in open(f):
        p = line.rstrip('\n').split('\t')
        if not p[0].isdigit(): continue
        add(R, 'R', int(p[0]), int(p[1]), p[3], 'M1')
for line in open('/tmp/mm/m1/results/m2_values.txt'):
    p = line.split()
    if len(p) == 3 and p[0].isdigit(): add(R, 'R', int(p[0]), int(p[1]), p[2], 'M2')
cur = None
for line in open('/tmp/mm/m3/results/SUMMARY.md'):
    m = re.match(r'## K = (\d+)', line)
    if m: cur = int(m.group(1)); continue
    m = re.match(r'\| (\d+) \| (\d+/\d+|\d+) \|', line)
    if m and cur: add(W, 'W', cur, int(m.group(1)), m.group(2), 'M3')
for line in open('/tmp/mm/m3/data/m2_W.txt'):
    p = line.split()
    if len(p) == 3 and p[0].isdigit(): add(W, 'W', int(p[0]), int(p[1]), p[2], 'M2')
fr = set()
for line in open('/tmp/mm/m3/results/compare_friedman_W.tsv'):
    p = line.rstrip('\n').split('\t')
    if p[0].isdigit() and p[4] not in ('', '-'): fr.add(('W', int(p[0]), int(p[1])))
for line in open('/tmp/mm/m1/results/friedman_compare.txt'):
    m = re.match(r'K=(\d+) N=(\d+)\s+opt=(\S+)\s+friedman=(\S+)', line)
    if m: fr.add(('R', int(m.group(1)), int(m.group(2))))
out = []
for obj, d in (('R', R), ('W', W)):
    for (K, N), (v, who) in sorted(d.items()):
        out.append(dict(obj=obj, K=K, N=N, num=v.numerator, den=v.denominator, src=sorted(who), friedman=(obj, K, N) in fr))
json.dump(out, open('/tmp/paper/values.json', 'w'))
print('values', len(out), 'friedman', len(fr))
