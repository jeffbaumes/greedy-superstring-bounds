# weighted ceilings: token weights given per letter; pads = min of the two differing gaps
import itertools,sys,functools
al=sys.argv[1]; maxlen=int(sys.argv[2]); maxm=int(sys.argv[3]); maxw=int(sys.argv[4]); lo=float(sys.argv[5])
def neck(w): return min(w[i:]+w[:i] for i in range(len(w)))
def prim(w): return all(w!=w[:k]*(len(w)//k) for k in range(1,len(w)) if len(w)%k==0)
cy=sorted({''.join(t) for n in range(1,maxlen+1) for t in itertools.product(al,repeat=n) if ''.join(t)==neck(''.join(t)) and prim(''.join(t)) and any(x in 'BD' for x in t)})
from math import gcd
out=[]
for wts in itertools.product(range(1,maxw+1),repeat=len(al)):
    if functools.reduce(gcd,wts)>1 or len(set(wts))==1: continue
    wt=dict(zip(al,wts))
    def lcf(u,v,same):
        best=0
        for i in range(len(u)):
            for j in range(len(v)):
                pu,pv=u[i-1],v[j-1]
                if pu==pv and (same or pu not in 'BD'): continue
                L=min(wt[pu],wt[pv]);n=0
                while n<2*(len(u)+len(v)):
                    x=u[(i+n)%len(u)];y=v[(j+n)%len(v)]
                    if x!=y or (not same and x in 'BD'): L+=min(wt[x],wt[y]);break
                    L+=wt[x];n+=1
                else: continue
                best=max(best,L)
        return best
    S={(u,v):lcf(u,v,True) for u in cy for v in cy if u!=v}; H={(u,v):lcf(u,v,False) for u in cy for v in cy}
    for m in range(1,maxm+1):
        for c in itertools.combinations(cy,m):
            if not all(any(l in w for w in c) for l in al): continue
            W=sum(wt[x] for w in c for x in w)
            key={w:max(H[w,v] for v in c) for w in c};left=set(c);O=0
            while left:
                b=max(left,key=lambda w:key[w]);left.remove(b);O+=key[b]
                for w in left: key[w]=max(key[w],S[b,w])
            ceil=1+O/W-(O-W)/(2*W)
            if ceil>lo+1e-9: out.append((-round(ceil,4),wts,W,c))
out.sort()
for o in out: print(o)
