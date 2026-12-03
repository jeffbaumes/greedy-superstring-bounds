import itertools,sys
al=sys.argv[1]; maxlen=int(sys.argv[2]); maxm=int(sys.argv[3]); maxW=int(sys.argv[4]); lo=float(sys.argv[5])
def neck(w): return min(w[i:]+w[:i] for i in range(len(w)))
def prim(w): return all(w!=w[:k]*(len(w)//k) for k in range(1,len(w)) if len(w)%k==0)
cy=[]
for n in range(1,maxlen+1):
    for t in itertools.product(al,repeat=n):
        w=''.join(t)
        if w==neck(w) and prim(w) and any(x in 'BD' for x in w): cy.append(w)
def lcf(u,v,same):
    best=0
    for i in range(len(u)):
        for j in range(len(v)):
            n=0
            while n<2*(len(u)+len(v)):
                x=u[(i+n)%len(u)];y=v[(j+n)%len(v)]
                if x!=y or (not same and x in 'BD'): break
                n+=1
            else: continue
            best=max(best,n+2)
    return best
S={(u,v):lcf(u,v,True) for u in cy for v in cy if u!=v}; H={(u,v):lcf(u,v,False) for u in cy for v in cy}
def canon(c):
    maps=[{}]
    if 'C' in al: maps=[dict(),dict(zip('AC','CA'))]
    if 'D' in al: maps=[dict(),dict(zip('BD','DB'))]
    if 'C' in al and 'D' in al: maps=[dict(),dict(zip('AC','CA')),dict(zip('BD','DB')),dict(zip('ABCD','CDAB'))]
    return min(tuple(sorted(neck(''.join(m.get(x,x) for x in w)) for w in c)) for m in maps)
seen=set();out=[]
for m in range(1,maxm+1):
    for c in itertools.combinations(cy,m):
        W=sum(map(len,c))
        if W>maxW: continue
        if 'C' in al and not any('C' in w for w in c): continue
        if 'D' in al and not any('D' in w for w in c): continue
        k=canon(c)
        if k in seen: continue
        seen.add(k)
        key={w:max(H[w,v] for v in c) for w in c};left=set(c);O=0
        while left:
            b=max(left,key=lambda w:key[w]);left.remove(b);O+=key[b]
            for w in left: key[w]=max(key[w],S[b,w])
        ceil=1+O/W-(O-W)/(2*W)
        if ceil>lo+1e-9: out.append((-ceil,W,c))
out.sort(key=lambda t:(t[1],t[0]))
for _,W,c in out: print(*c)
