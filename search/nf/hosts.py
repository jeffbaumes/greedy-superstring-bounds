import itertools,sys
# host = tuple of tokens. private: B,D,u,v (and B2). Canonical under reversal, renaming inside classes, and rotations that keep the private sharing.
PRIV=set('BDuv')
SW=[('A','C'),('B','D'),('x','y'),('u','v')]
def ren(w):
    opts=[w]
    for a,b in SW:
        t={a:b,b:a}
        opts+= [tuple((t.get(k[0],k[0])+k[1:]) for k in q) for q in opts]
    return opts
def rots(w):
    # rotate freely past common tokens; also past a private letter that occurs once
    out=[];n=len(w);from collections import Counter
    c=Counter(k[0] for k in w)
    cur=w;res=[w]
    # forward
    for d in(1,-1):
        cur=w
        for _ in range(n):
            k=cur[0] if d==1 else cur[-1]
            if k[0] in PRIV and c[k[0]]>1: break
            cur=cur[1:]+cur[:1] if d==1 else cur[-1:]+cur[:-1]
            res.append(cur)
    return res
def canon(w):
    best=None
    for q in (w,w[::-1]):
        for r in rots(q):
            for z in ren(r):
                if best is None or z<best: best=z
    return best
def prim(w):
    n=len(w)
    if any(k[0] in PRIV for k in w): return True
    return False
def gen(tokens,T,filt=lambda w:True):
    s=set()
    for w in itertools.product(tokens,repeat=T):
        if prim(w) and filt(w):
            s.add(canon(w))
    return sorted(s)
def name(w): return ''.join(w)
if __name__=='__main__':
    which=sys.argv[1]
    if which=='s1':
        for T in (3,4,5,6):
            for w in gen('ABCD',T):print(name(w))
    if which=='s2':
        seen=set()
        for T in (2,3,4,5):
            for base in itertools.product('AB',repeat=T):
                for z in ('x','u','xx','uu','xu','xy','uv'):
                    for pos in itertools.product(range(T),repeat=len(z)):
                        w=[]
                        for i in range(T):
                            for q,p in zip(z,pos):
                                if p==i:w.append(q)
                            w.append(base[i])
                        w=tuple(w)
                        if any(a in 'xyuv' and b in 'xyuv' for a,b in zip(w,w[1:]+w[:1])):continue
                        if prim(w):seen.add(canon(w))
        for w in sorted(seen,key=lambda w:(len(w),w)):print(name(w))
    if which=='s3':
        for T in (2,3,4,5):
            for w in gen(['A','A2','B','B2'],T,lambda w:any('2' in k for k in w) and any('2' not in k for k in w) and sum(2 if '2' in k else 1 for k in w)<=8):print(name(w))
    if which=='s4':
        for w in gen('AB',7):print(name(w))
        for w in gen('AB',8):print(name(w))
