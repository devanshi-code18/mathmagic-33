import csv, time, sys
from fractions import Fraction
from w3ref import FixedX
t0=time.time()
m3={int(r['N']):Fraction(int(r['num']),int(r['den'])) for r in csv.DictReader(open('/tmp/m3repo/results/values_W_K3.tsv'),delimiter='\t')}
t2={}
for line in open('/tmp/t2repo/values_W_K3_p23_N300.tsv'):
    s=line.split('\t')
    if s[0].strip().isdigit():
        try: t2[int(s[0])]=Fraction(int(s[2]),int(s[3]))
        except Exception: pass
fx=FixedX(2,1); bad=0; Nmax=int(sys.argv[1])
for N in range(Nmax+1):
    v=fx.PW(N)
    if N in m3 and v!=m3[N]: bad+=1; print('M3 mismatch',N)
    if N in t2 and v!=t2[N]: bad+=1; print('T2 mismatch',N)
print('N<=',Nmax,'mismatches',bad,'M3 compared',len([n for n in m3 if n<=Nmax]),'T2 compared',len([n for n in t2 if n<=Nmax]),'time',round(time.time()-t0,1))
print('P_W(3,%d)='%Nmax, float(fx.PW(Nmax)))
