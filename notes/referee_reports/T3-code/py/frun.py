import sys, time, math
from policies import *
# usage: frun.py R|W K pnum pden Nmax thrfactor every
which=sys.argv[1]; K=int(sys.argv[2]); pn=int(sys.argv[3]); pd=int(sys.argv[4]); Nmax=int(sys.argv[5])
tf=float(sys.argv[6]); every=int(sys.argv[7])
p=pn/pd; C=C_a(1/K,p)
thr = tf*math.exp(-Nmax*C) if tf>0 else 0.0
print(f"# {which} K={K} p={pn}/{pd} C={C:.10f} thr={thr:.3e}", flush=True)
t0=time.time()
if which=='R':
    for N,eR,eW,ns,dr in r_fdp(K,p,Nmax,thr):
        if N%every==0 or N==Nmax:
            print(N, ns, f"{eR:.10e} {eW:.10e} {math.log(eR)+N*C:.6f} {math.log(eW)+N*C:.6f} {dr:.2e} {time.time()-t0:.0f}", flush=True)
else:
    for N,e,ns,dr in w_fdp(K,p,Nmax,thr):
        if N%every==0 or N==Nmax:
            print(N, ns, f"nan {e:.10e} nan {math.log(e)+N*C:.6f} {dr:.2e} {time.time()-t0:.0f}", flush=True)
