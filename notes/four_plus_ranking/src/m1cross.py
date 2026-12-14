# cross-check with M1's independent optimum at p = 2/3: weight(F) = sum F[i] 2^i must be <= M1's weight, with equality
# for every strategy optimal at 2/3; the p->1 lexicographic optimum below M1's weight proves p-dependence at that N.
import sys
K=int(sys.argv[1]); m1={}
for l in open('computation/ranking_dp/results/R_K%d.tsv' % K):
    t=l.split('\t')
    if t[0]==str(K): m1[int(t[1])]=int(t[2])
def rd(f):
    d={}
    for l in open(f):
        t=l.split(); d[int(t[3])]=list(map(int,t[t.index('F')+1:]))
    return d
top=rd(sys.argv[2]); bot=rd(sys.argv[3])
for N in sorted(top):
    if N not in m1: continue
    wt=sum(c*2**i for i,c in enumerate(top[N])); wb=sum(c*2**i for i,c in enumerate(bot[N]))
    flag = 'p->1 optimum NOT optimal at 2/3' if wt < m1[N] else ('equal' if wt == m1[N] else 'ERROR above M1')
    if wb > m1[N]: flag += ' ERROR'
    print(N, m1[N], wt, wb, flag)
