import math
def I(v,p):
    q=1-p
    if v<=-1 or v>=1:
        if v==1: return -math.log(p)
        if v==-1: return -math.log(q)
        return float('inf')
    return (1+v)/2*math.log((1+v)/(2*p))+(1-v)/2*math.log((1-v)/(2*q))
def Phi(tau,mu,p):
    q=1-p
    h=mu*tau/2
    m=1-tau
    if h<=0: return tau*I(mu,p)+m*I(0,p) if True else None
    # weak walk from height h with m games: adversary cost min(h log(p/q), m I(-h/m) if m(p-q)>=h)
    c=h*math.log(p/q)
    if m>0 and h/m<1: c=min(c, m*I(-h/m,p)) if m*(p-q)>=h else c
    return tau*I(mu,p)+c
for p in [0.6,2/3,0.75,0.9,0.99]:
    best=(1e9,None)
    for i in range(0,1001):
        tau=i/1000
        for k in range(-100,1001):
            mu=k/1000
            v=Phi(tau,mu,p)
            if v<best[0]: best=(v,(tau,mu))
    I0=I(0,p)
    print(f"p={p:.4f} I0={I0:.5f} minPhi={best[0]:.5f} at tau,mu={best[1]}  typical mu={2*p-1:.3f}")
