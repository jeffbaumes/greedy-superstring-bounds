import sys
P=10**12
H=None;R=[];C={}
for l in open(sys.argv[1]):
    t=l.split()
    if t[0]=='H':H=list(map(int,t[1:]))
    elif t[0]=='R':R.append((int(t[1]),int(t[2]),int(t[3]),int(t[4]),int(t[5]),list(map(int,t[6:]))))
    else:C[int(t[1]),int(t[2])]=list(map(int,t[3:]))
def occ(L,g,Rr):
    n=len(H);k=len(g);o=[]
    for j in range(n-k+1):
        if H[j:j+k]==g and (j>0 and L<=H[j-1]-1) and (j+k<n and Rr<=H[j+k]-1):o.append(j)
    return o
print("H total/P",sum(H)/P,"gaps",len(H))
val={}
for (b,i),w in C.items():
    for x in w: val.setdefault(x,set()).add(b)
print("distinct gap values",len(val))
def nm(x):
    s=val.get(x); return '?' if s is None else ('N' if len(s)>1 else 'p%d'%list(s)[0])
print(' '.join(nm(x) for x in H))
from collections import Counter
print(Counter(nm(x) for x in H))
for b,i,L,Rr,d,g in R:
    w=sum(C[b,i]);ln=L+Rr+1+sum(g);base=ln-w
    # prefix of length base
    rem=base-L-1;k=0
    while k<len(g) and rem>=g[k]: rem-=g[k];k+=1
    o=occ(L,g[:k],rem)
    if b in(3,4): print(b,i,"len %.6f w %.6f base %.6f dx %.6f"%(ln/P,w/P,base/P,d/P),"base occurrences",len(o),"prefix L=%.3f gaps %s R=%.3f"%(L/P,[nm(x) for x in g[:k]],rem/P))
