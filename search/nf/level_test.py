# Test: (1) cycle-allowed greedy has tie-independent open-path counts k_W(l). (2) k_G(l) = k_W(l) + e(l), 0 <= e(l) <= #stuck events at overlap >= l.
# stuck event = (last,first) of one path, both free at the moment their overlap level is processed and it is never usable (cycle-closing) while otherwise available.
import random
def ov(a,b,self=False):
    for l in range(min(len(a),len(b))-1,0,-1):
        if a.endswith(b[:l]): return l
    return 0
def run(V,rnd,cyc):
    n=len(V);o=[[ov(a,b) for b in V] for a in V]
    out=[-1]*n;inn=[-1]*n;fst=list(range(n));lst=list(range(n));k={};stuck=[];open_=n
    mx=max(map(max,o))
    for l in range(mx,-1,-1):
        while True:
            c=[(a,b) for a in range(n) for b in range(n) if out[a]<0 and inn[b]<0 and o[a][b]>=l and (cyc or fst[a]!=b)]
            # greedy order: only edges of level exactly l remain besides blocked ones
            if not c: break
            m=max(o[a][b] for a,b in c); a,b=rnd.choice([e for e in c if o[e[0]][e[1]]==m])
            out[a]=b;inn[b]=a;open_-=1
            if fst[a]!=b: s=fst[a];t=lst[b];lst[s]=t;fst[t]=s
        for a in range(n):
            if out[a]<0 and inn[fst[a]]<0 and o[a][fst[a]]==l: stuck.append((l,a,fst[a]))
        k[l]=open_
    return k,stuck
rnd=random.Random(5);bad1=bad2=bad0=0;tight=0;N=0
for t in range(4000):
    al='ab' if rnd.random()<.6 else 'abc'
    V=list({''.join(rnd.choice(al) for _ in range(rnd.randint(2,8))) for _ in range(rnd.randint(3,9))})
    V=[a for a in V if not any(a!=b and a in b for b in V)]
    if len(V)<3: continue
    N+=1
    ks=[run(V,rnd,True)[0] for _ in range(3)]
    if any(k!=ks[0] for k in ks): bad0+=1
    for _ in range(3):
        k,st=run(V,rnd,False)
        for l in k:
            if l==0: continue
            e=k[l]-ks[0][l];s=sum(1 for x in st if x[0]>=l)
            if e<0: bad1+=1
            if e>s: bad2+=1
            if e==s and s>0: tight+=1
print(N,"tie-dependence of k_W:",bad0,"e<0:",bad1,"e>stuck:",bad2,"tight:",tight)
