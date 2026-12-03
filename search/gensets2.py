# like gensets.py but letters F,H = private B,D of the NEXT block (chains without a hub). Symbolic Prim over several blocks.
import itertools,sys,functools
al=sys.argv[1]; maxlen=int(sys.argv[2]); maxm=int(sys.argv[3]); maxW=int(sys.argv[4]); lo=float(sys.argv[5])
def neck(w): return min(w[i:]+w[:i] for i in range(len(w)))
def prim(w): return all(w!=w[:k]*(len(w)//k) for k in range(1,len(w)) if len(w)%k==0)
cy=sorted({''.join(t) for n in range(1,maxlen+1) for t in itertools.product(al,repeat=n) if ''.join(t)==neck(''.join(t)) and prim(t and ''.join(t)) and any(x in 'BDFH' for x in t)},key=lambda w:(len(w),w))
# drop cycles that use only next-block privates (equal to a this-block cycle shifted)
cy=[w for w in cy if any(x in 'BD' for x in w)]
def inst(w,b):
    r=[]
    for x in w:
        if x in 'AC': r.append(x)
        elif x in 'BD': r.append(x+str(b))
        else: r.append({'F':'B','H':'D'}[x]+str(b+1))
    return tuple(r)
@functools.lru_cache(None)
def lcf(u,v):
    best=0
    for i in range(len(u)):
        for j in range(len(v)):
            n=0
            while n<2*(len(u)+len(v)):
                if u[(i+n)%len(u)]!=v[(j+n)%len(v)]: break
                n+=1
            else: return -1   # same cycle
            best=max(best,n+2)
    return best
def total(c,r):
    N=[inst(w,b) for b in range(r) for w in c]
    key=[0]*len(N);inn=[0]*len(N);O=0
    for t in range(len(N)):
        b=max((i for i in range(len(N)) if not inn[i]),key=lambda i:key[i]);inn[b]=1;O+=key[b]
        for i in range(len(N)):
            if not inn[i]:
                l=lcf(N[b],N[i])
                if l<0: return None
                key[i]=max(key[i],l)
    return O
out=[]
for m in range(1,maxm+1):
    for c in itertools.combinations(cy,m):
        W=sum(map(len,c))
        if W>maxW: continue
        if not any(('F' in w or 'H' in w) for w in c): continue
        if 'D' in al and not any('D' in w for w in c): continue
        if 'A' in al and not any('A' in w for w in c): continue
        a=total(c,3);b=total(c,5)
        if a is None or b is None: continue
        O=(b-a)/2; ceil=1+O/W-(O-W)/(2*W)
        if ceil>lo+1e-9: out.append((W,-ceil,c))
out.sort()
for W,ce,c in out: print(*c)
