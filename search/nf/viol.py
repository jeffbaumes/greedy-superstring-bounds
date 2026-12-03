import sys,re,random
from hit import parse,build,ovs,selfov
cls=lambda d:0 if d==0 else 1 if d==1 else 2 if d==-1 else 3
b=parse(sys.argv[1])[0];m=len(b['S'])
pr=list(map(int,[l for l in open(sys.argv[1]) if l.startswith('   pr')][0].split()[1:]))
PR=lambda x,y:pr[((x%m)*m+(y%m))*4+cls(y//m-x//m)]
def scan(V,O,so,key,cyc):
    N=len(V);ed=[]
    for x in range(N):
        for y in range(N):
            o=so[x] if x==y else O[x][y]
            ed.append((-o,-key(x,y),x,y))
    ed.sort();out=[-1]*N;inn=[-1]*N;fs=list(range(N));ls=list(range(N));tot=0;last={}
    for k,(o,_,x,y) in enumerate(ed):
        if out[x]>=0 or inn[y]>=0: continue
        if not cyc and fs[x]==y: continue
        out[x]=y;inn[y]=x;tot-=o
        if not cyc: s=fs[x];t=ls[y];ls[s]=t;fs[t]=s
    L=sum(map(len,V))
    if not cyc: return L-tot,out
    seen=set();OM=0
    for i in range(N):
        if i in seen: continue
        x=i;mn=10**9
        while x not in seen: seen.add(x);mn=min(mn,so[x] if out[x]==x else O[x][out[x]]);x=out[x]
        OM+=mn
    return L-tot,OM
for P in map(int,sys.argv[2].split(',')):
    for r in map(int,sys.argv[3].split(',')):
        V,H=build(b,r,P)
        # minimal piece of H containing all strings
        lo=min(H.find(v) for v in V);hi=max(H.find(v)+len(v) for v in V);h=hi-lo
        assert all(v in H[lo:hi] for v in V) and not any(i!=j and x in y for i,x in enumerate(V) for j,y in enumerate(V))
        O=ovs(V);so=selfov(V);G,_=scan(V,O,so,PR,False);W,OM=scan(V,O,so,PR,True)
        oms=[]
        for s in range(40):
            rnd=random.Random(s);k={};oms.append(scan(V,O,so,lambda x,y:rnd.random(),True)[1])
        print(f'P={P} r={r}: G={G/P:.3f} W={W/P:.3f} OM coupled={OM/P:.3f} max over 40 ties={max(oms)/P:.3f} |H|={h/P:.3f}  2G-2W-|H|={(2*G-2*W-h)/P:.3f}  excess coupled={(2*G-2*W-OM-h)/P:.3f} with max ties={(2*G-2*W-max(oms)-h)/P:.3f}  G/|H|={G/h:.3f}',flush=True)
