import sys,random
exec(open('viol.py').read().split("for P in map(int")[0])
P=int(sys.argv[2]);r=int(sys.argv[3]);its=int(sys.argv[4])
V,H=build(b,r,P);N=len(V);lo=min(H.find(v) for v in V);hi=max(H.find(v)+len(v) for v in V);h=hi-lo
O=ovs(V);so=selfov(V)
def order(key): return sorted(((so[x] if x==y else O[x][y]),key(x,y),x,y) for x in range(N) for y in range(N))[::-1]
def engine(key):return sorted(((-(so[x] if x==y else O[x][y]),-key(x,y),x,y) for x in range(N) for y in range(N)))
def M(ed):
    mo=[-1]*N;mi=[-1]*N;mp={}
    for k,(o,_,x,y) in enumerate(ed):
        if mo[x]<0 and mi[y]<0: mo[x]=y;mi[y]=x;mp[x]=k
    return mo,mp
def G(ed):
    out=[-1]*N;inn=[-1]*N;fs=list(range(N));ls=list(range(N))
    for o,_,x,y in ed:
        if out[x]>=0 or inn[y]>=0 or fs[x]==y: continue
        out[x]=y;inn[y]=x;s=fs[x];t=ls[y];ls[s]=t;fs[t]=s
    return out
ov=lambda x,y: so[x] if x==y else O[x][y]
L=sum(map(len,V));ed=engine(PR);go=G(ed);g=L-sum(O[x][go[x]] for x in range(N) if go[x]>=0);mo,mp=M(ed);W=L-sum(ov(x,mo[x]) for x in range(N))
seen=set();OM=OB=chg=sharp=opens=0;SB=[]
for i in range(N):
    if i in seen: continue
    c=[];x=i
    while x not in seen: seen.add(x);c.append(x);x=mo[x]
    last=max(c,key=lambda x:mp[x]);oD=ov(last,mo[last]);OM+=oD;w=sum(len(V[x])-ov(x,mo[x]) for x in c);cut=[x for x in c if go[x]!=mo[x]];s=[ov(x,mo[x]) for x in cut]
    if len(cut)==1:
        if cut[0]==last: OB+=oD;SB+=c
    else:
        ch=sum(s)-max(s);chg+=ch;sharp+=min(ch,w);opens+=ch>max(oD,w)
print(f'P={P} r={r} strings={N}  in units of P: G={g/P:.3f} W={W/P:.3f} |H|={h/P:.3f} O_M={OM/P:.3f} O_B={OB/P:.3f} charge={chg/P:.3f} sharp={sharp/P:.3f} open cycles={opens}')
print(f' coupled JM: lhs-rhs={(2*g-2*W-OM-h)/P:.3f}   theorem (with |H| for OPT(S_B)): {(2*g-2*W-OB-chg-h)/P:.3f}   SHARP with |H|: {(2*g-2*W-OB-sharp-h)/P:.3f}   G-(|H|+1.5W)={(g-h-1.5*W)/P:.3f}')
# maximise O_M over ties
def omv(key):
    mo,mp=M(engine(key));seen=set();t=0
    for i in range(N):
        if i in seen: continue
        x=i;mn=1<<60
        while x not in seen: seen.add(x);mn=min(mn,ov(x,mo[x]));x=mo[x]
        t+=mn
    return t
rnd=random.Random(1);best=0
for start in range(3):
    if start==0: T={(x,y):PR(x,y)/100 for x in range(N) for y in range(N)}
    elif start==1: T={(x,y):rnd.random() for x in range(N) for y in range(N)}
    else: T={(x,y):(1-abs(x//m-y//m)/r)+0.1*rnd.random() for x in range(N) for y in range(N)}
    # class-level then edge-level hill climbing
    cur=omv(lambda x,y:T[x,y])
    for it in range(its):
        S=dict()
        if rnd.random()<.5:
            i,j,d=rnd.randrange(m),rnd.randrange(m),rnd.randint(-1,2);val=rnd.random()*1.5
            for x in range(N):
                for y in range(N):
                    if x%m==i and y%m==j and (y//m-x//m==d or (d==2 and abs(y//m-x//m)>1)): S[x,y]=T[x,y];T[x,y]=val+0.01*rnd.random()
        else:
            x=rnd.randrange(N)
            for y in range(N): S[x,y]=T[x,y];T[x,y]=rnd.random()*1.5
        v=omv(lambda x,y:T[x,y])
        if v>=cur: cur=v
        else:
            for k in S:T[k]=S[k]
    best=max(best,cur);print(f'  start {start}: max O_M found {cur/P:.3f}',flush=True)
print(f' JM with best O_M found: lhs-rhs={(2*g-2*W-best-h)/P:.3f}  (needs O_M >= {(2*g-2*W-h)/P:.3f})')
