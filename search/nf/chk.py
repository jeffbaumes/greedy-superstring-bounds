import sys,random
from hit import parse,build,selfov
def kmp(a,b):
    s=b+'#'+a;pi=[0]*len(s)
    for i in range(1,len(s)):
        k=pi[i-1]
        while k and s[i]!=s[k]:k=pi[k-1]
        pi[i]=k+(s[i]==s[k])
    return pi[-1]
def mg(V,O,seed):
    rnd=random.Random(seed);N=len(V);ed=sorted(((-O[a][b],rnd.random(),a,b) for a in range(N) for b in range(N)))
    mo=[-1]*N;mi=[-1]*N
    for o,_,a,b in ed:
        if mo[a]<0 and mi[b]<0: mo[a]=b;mi[b]=a
    W=sum(map(len,V))-sum(O[a][mo[a]] for a in range(N));OM=0;seen=set()
    for i in range(N):
        if i in seen: continue
        x=i;mn=10**9
        while x not in seen: seen.add(x);mn=min(mn,O[x][mo[x]]);x=mo[x]
        OM+=mn
    return W,OM
P=1200
for b in parse(sys.argv[1])[:int(sys.argv[2])]:
    res=[]
    for r in (2,4):
        V,H=build(b,r,P)
        if any(v not in H for v in V): print('not in host');break
        sub=sum(1 for i,x in enumerate(V) for j,y in enumerate(V) if i!=j and x in y)
        so=selfov(V);O=[[so[i] if i==j else kmp(V[i],V[j]) for j in range(len(V))] for i in range(len(V))]
        res.append([mg(V,O,s) for s in range(6)]+[sub])
    else:
        W4=res[1][0][0];W2=res[0][0][0];om=[sorted(x[1] for x in z[:6]) for z in res]
        print(b['host'],'claimed J %.4f'%b['score'],'sub',res[0][6],res[1][6],'W/block slope %.3f avg %.3f'%((W4-W2)/2/P,W4/4/P),'O_M r=4 range per block %.3f..%.3f'%(om[1][0]/4/P,om[1][-1]/4/P),'host',b['W'],flush=True)
