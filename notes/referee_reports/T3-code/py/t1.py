import sys, time
from policies import *
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); which=sys.argv[3]
t0=time.time()
if which=='R':
    for N,eR,eW,den,ns in r_dp(K,2,3,Nmax):
        if N%5==0: print(N,ns,eR/den,eW/den,round(time.time()-t0,1),flush=True)
else:
    for N,e,den,ns in w_dp(K,2,3,Nmax):
        if N%5==0: print(N,ns,e/den,round(time.time()-t0,1),flush=True)
