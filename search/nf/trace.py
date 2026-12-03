import sys,itertools
def ov(a,b):
    for l in range(min(len(a),len(b))-1,0,-1):
        if a.endswith(b[:l]): return l
    return 0
S=sys.argv[1:]
for a in S: print(a,[ov(a,b) for b in S])
best=None
def run(strs,tr,tot,mx):
    global best
    prs=[(ov(a,b),i,j) for i,a in enumerate(strs) for j,b in enumerate(strs) if i!=j]
    if len(strs)==1:
        if best is None or len(strs[0])>best[0]: best=(len(strs[0]),tr)
        return
    m=max(p[0] for p in prs)
    for o,i,j in prs:
        if o==m:
            n=[s for k,s in enumerate(strs) if k not in(i,j)]+[strs[i]+strs[j][o:]]
            run(n,tr+[(o,strs[i],strs[j])],tot+o,mx)
run(S,[],0,0)
print(best[0]);[print(x) for x in best[1]]
