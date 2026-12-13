import math, csv
from fractions import Fraction
def C(K,p): a=1/K; q=1-p; return -math.log(p**a*q**(1-a)+p**(1-a)*q**a)
def opt_R(K):
    out={}
    f='/tmp/m1repo/results/R_K3_big.tsv' if K==3 else f'/tmp/m1repo/results/R_K{K}.tsv'
    for row in csv.DictReader(open(f), delimiter='\t'):
        out[int(row['N'])]=1-Fraction(row['prob'])
    return out
def opt_W(K):
    out={}
    for row in csv.DictReader(open(f'/tmp/m3repo/results/values_W_K{K}.tsv'), delimiter='\t'):
        out[int(row['N'])]=1-Fraction(int(row['num']),int(row['den']))
    return out
def pol(which,K):
    out={}
    for line in open(f'small/{which}_K{K}.log'):
        if line.startswith('#'): continue
        s=line.split(); out[int(s[0])]=float(s[2] if which=='R' else s[3])
    return out
for which in 'RW':
    for K in (3,4,5):
        c=C(K,2/3); o=opt_R(K) if which=='R' else opt_W(K); po=pol(which,K)
        Ns=sorted(set(o)&set(po)); Nm=max(Ns)
        print(f'{which} K={K} C={c:.5f} Nmax={Nm}')
        pts=[n for n in Ns if n%(10 if Nm>60 else 5)==0 or n==Nm]
        for n in pts:
            go=math.log(float(o[n]))+n*c; gp=math.log(po[n])+n*c
            # local slopes over window of K (to damp parity) 
            w=2*K
            if n-w in o:
                ro=-(math.log(float(o[n]))-math.log(float(o[n-w])))/w; rp=-(math.log(po[n])-math.log(po[n-w]))/w
            else: ro=rp=float('nan')
            print(f'  N={n:4d} opt_err={float(o[n]):.4e} pol_err={po[n]:.4e} ratio={po[n]/float(o[n]):7.3f}  g_opt={go:7.3f} g_pol={gp:7.3f}  rate_opt={ro:.4f} rate_pol={rp:.4f}')
