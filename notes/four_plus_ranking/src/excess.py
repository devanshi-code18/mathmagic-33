import sys
best={}
for l in open(sys.argv[1]):
    if l.startswith('EXCESS'):
        t=l.split(); r=int(t[2]); n=int(t[4]); e=int(t[6])
        if e>best.get(n,(0,))[0]: best[n]=(e,r,' '.join(t[7:]))
run=0
for n in sorted(best):
    if best[n][0]>run:
        run=best[n][0]; print('first N with excess',run,':',n,'r',best[n][1],best[n][2])
