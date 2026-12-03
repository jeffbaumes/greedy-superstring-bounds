import sys,re
from hit import parse,build,ovs,greedy
cls=lambda d:0 if d==0 else 1 if d==1 else 2 if d==-1 else 3
for b in parse(sys.argv[1]):
    m=len(b['S']);pl=set()
    for x in re.findall(r'(\d+)\.(\d+)>(\d+)\.(\d+):',b['merges']):
        a,i,c,j=map(int,x);pl.add((i,j,cls(c-a)))
    for P in map(int,sys.argv[2].split(',')):
        g=[];ok=True
        for r in (2,5):
            V,H=build(b,r,P);O=ovs(V);ok&=all(v in H for v in V) and not any(i!=j and x in y for i,x in enumerate(V) for j,y in enumerate(V))
            g.append(sum(map(len,V))-greedy(O,len(V),lambda x,y:(x%m,y%m,cls(y//m-x//m)) in pl)[0])
        hb=len(build(b,2,P)[1])/5
        print(b['host'],'claimed',b['score'],'P',P,'valid',ok,'greedy slope/|H block|= %.4f'%((g[1]-g[0])/3/hb),flush=True)
