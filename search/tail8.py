import sys; sys.path.insert(0,'/home/jeff/code/superstring')
from ring import build
from verify import greedy, trail_pref, check_superstring
from shibata_v1 import euler_superstring
def run(t):
    k=8; cyc=[('abababaB','bababaB'),('Baba','BabaBab')]
    S,walks=build(k,cyc,t); hub='abababa'; sig,tau='Y'+hub,hub+'W'
    H0=euler_superstring(S,k)
    blk=lambda b: None
    base=trail_pref(walks,k); km=lambda w:(w[:k],w[-k:])
    ex={(km(walks[2*i+1])[1],km(walks[2*i])[0]) for i in range(t)}|{(sig,tau)}
    g,_=greedy(S+[sig,tau],lambda a,b:2*base(a,b)+((a,b) in ex)); check_superstring(S+[sig,tau],g)
    # tour from hub: B ab a B aba ... built by Euler from hub
    from collections import defaultdict
    H=hub
    for i in range(t):
        b=chr(0x100+i); E=[e for e in S if b in e]; adj=defaultdict(list)
        for e in E: adj[e[:-1]].append(e)
        st=[(hub,'')];o=[]
        while st:
            v,c=st[-1]
            if adj[v]: e=adj[v].pop(); st.append((e[1:],e[-1]))
            else: st.pop(); o.append(c)
        H+=''.join(reversed(o))
    H='Y'+H+'W'; check_superstring(S+[sig,tau],H)
    return len(S)+2,len(g),len(H),len(g)/len(H)
for t in (9,10): print(t,run(t))
