# Enumerate leaves of the 3-pile process (policy P*): state (a,C,R); a<=C sorted adjacent, R long.
# xi labels: W=+1, L=-1, T-children: keep-cap child = +1, swap child = -1 (lab=0) or reversed (lab=1).
import sys
def children(st):
    a,C,R=st
    if a==0:
        out=[]
        for (c,r),lab in (((C,R),+1),((R,C),-1)):
            x,y=1,c
            if y<x: x,y=y,x
            out.append(((x,y,r),lab,'T'))
        return out
    # W
    if a<C: w=(a+1,C,R)
    else: w=(a,a+1,R)
    l=(a-1,C,R)
    return [(w,+1,'W'),(l,-1,'L')]
def maxalt(xs,s):
    # max over alternating-sign segmentations with at most s switches, first sign +, of sum eps*x
    # DP: best[k][sign]
    NEG=-10**9
    best=[[NEG,NEG] for _ in range(s+1)]
    best[0][0]=0  # sign index 0 => +
    for x in xs:
        nb=[[NEG,NEG] for _ in range(s+1)]
        for k in range(s+1):
            for sg in (0,1):
                if best[k][sg]==NEG: continue
                v=best[k][sg]+(x if sg==0 else -x)
                if v>nb[k][sg]: nb[k][sg]=v
                if k<s:
                    v2=best[k][sg]+(x if sg==1 else -x)
                    if v2>nb[k+1][1-sg]: nb[k+1][1-sg]=v2
        best=nb
    return max(max(r) for r in best)
if __name__=='__main__':
    N=int(sys.argv[1]); s=int(sys.argv[2]); lab=int(sys.argv[3])
    worst={}
    stack=[((0,0,0),[])]
    cnt=0
    while stack:
        st,xs=stack.pop()
        if len(xs)==N:
            a,C,R=st; Q=C+R-a
            phi=maxalt(xs,s)
            d=3*Q-phi
            worst[d]=worst.get(d,0)+1
            cnt+=1
            continue
        for ch,l,typ in children(st):
            x=l if (typ!='T' or lab==0) else -l
            stack.append((ch,xs+[x]))
    print('N',N,'switches',s,'lab',lab,'leaves',cnt,'max(3Q-phi)',max(worst),'dist of 3Q-phi (top)',sorted(worst.items())[-5:])
