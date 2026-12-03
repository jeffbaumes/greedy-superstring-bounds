import sys,random; sys.path.insert(0,'/home/jeff/code/superstring')
from collections import Counter
from verify import cyc_kmers, trail_pref, check_superstring, ov
from shibata_v1 import euler_superstring
from ring import build
K5=[[x.split('@') for x in l.split()] for l in (
 "Babaa@Baba BBa@BBaB Baa@aBaa Bba@BbaB BBaa@BBaa Bbaa@Bbaa Bbba@Bbba",
 "Bbabb@Bbab BBb@BBbB Bab@BabB Bbb@bBbb Baab@Baab BBbb@BBbb Babb@Babb",
 "Baaba@abaB BBa@BaBB Baa@aaBa Bab@BabB BBaa@aaBB Baab@aabB Babb@abbB")]
K8=[x.split('@') for x in "Babaabaa@x Bab@x".split()]
def fast(walks,k,r,tries,seed=0):
    """Greedy from the closed-walk strings on (legal after the overlap-(k-1) stage): overlaps computed on real strings."""
    rng=random.Random(seed); best=None; N=len(walks)
    O=[[ov(a,b) if i!=j else -1 for j,b in enumerate(walks)] for i,a in enumerate(walks)]
    return O
def full(cyc,k,t,seed,prio):
    S,walks=build(k,cyc,t); assert len(set(S))==len(S)
    m=len(cyc); d=k-1
    h=euler_superstring(S,k); check_superstring(S,h); assert len(h)==len(S)+d
    cur=list(walks); ends=[(i,i) for i in range(len(walks))]; log=Counter(); rng=random.Random(seed)
    while len(cur)>1:
        O=[(ov(cur[i],cur[j]),i,j) for i in range(len(cur)) for j in range(len(cur)) if i!=j]
        mx=max(o for o,_,_ in O)
        if mx==0: break
        c=[(i,j) for o,i,j in O if o==mx]
        key=lambda ij:(prio.get((ends[ij[0]][1]%m,ends[ij[1]][0]%m, ends[ij[0]][1]//m==ends[ij[1]][0]//m),0),rng.random())
        i,j=max(c,key=key); log[(mx,ends[i][1]%m,ends[j][0]%m,ends[i][1]//m==ends[j][0]//m)]+=1
        z=cur[i]+cur[j][mx:]; e=(ends[i][0],ends[j][1]); cur=[cur[q] for q in range(len(cur)) if q not in(i,j)]+[z]; ends=[ends[q] for q in range(len(ends)) if q not in(i,j)]+[e]
    g=''.join(cur); check_superstring(S,g); return len(S),len(g),len(h),log
for name,k,cyc,nb,gb in [("k5-%d"%i,5,c,26,51) for i,c in enumerate(K5)]+[("k8",8,[('abababaB','bababaB'),('Baba','BabaBab')],12,25),("k9",9,[('aacbaaccB','Baacbaac'),('Baacc','ccBaaccB')],14,29)]:
    t=3; best=None
    for seed in range(150):
        prio={}; rng=random.Random(seed)
        m=len(cyc)
        for a in range(m):
            for b in range(m):
                for s in (True,False): prio[(a,b,s)]=rng.random()
        r=full(cyc,k,t,seed,prio)
        if best is None or r[1]>best[1]: best=r
    print(name,'n=%d g=%d H=%d (target g/block %d)'%best[:3]+(gb,) if False else (name,best[:3],'target g=',gb*t),sorted(best[3].items()))
