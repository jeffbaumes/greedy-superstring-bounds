# Step-level gadgets for "mirror split": X0 -> A -> X with link X -> X0 rejected. Independent of the C++ engines.
import random,sys
def ov(a,b):
    for l in range(min(len(a),len(b))-1,0,-1):
        if a.endswith(b[:l]): return l
    return 0
def opt(V):
    n=len(V);o=[[ov(a,b) if i!=j else 0 for j,b in enumerate(V)] for i,a in enumerate(V)]
    d=[[-1]*n for _ in range(1<<n)]
    for i in range(n): d[1<<i][i]=0
    for m in range(1<<n):
        for i in range(n):
            if d[m][i]>=0:
                for j in range(n):
                    if not m>>j&1: d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+o[i][j])
    return sum(map(len,V))-max(d[-1])
def runs(V,trials,rnd):
    n=len(V);o=[[ov(a,b) for b in V] for a in V];best={}
    assert not any(i!=j and V[i] in V[j] for i in range(n) for j in range(n))
    for _ in range(trials):
        ed=sorted((-o[i][j],rnd.random(),i,j) for i in range(n) for j in range(n))
        out=[-1]*n;inn=[-1]*n;fs=list(range(n));ls=list(range(n));mo=[-1]*n;mi=[-1]*n;pos={}
        for k,(x,_,a,b) in enumerate(ed):
            pos[a,b]=k
            if mo[a]<0 and mi[b]<0: mo[a]=b;mi[b]=a
            if out[a]<0 and inn[b]<0 and fs[a]!=b:
                out[a]=b;inn[b]=a;s=fs[a];t=ls[b];ls[s]=t;fs[t]=s
        G=sum(map(len,V))-sum(o[a][out[a]] for a in range(n) if out[a]>=0)
        seen=set();N0=[];oth=[];NN=0;info=[];W=0;OB=0
        for i in range(n):
            if i in seen: continue
            c=[];x=i
            while x not in seen: seen.add(x);c.append(x);x=mo[x]
            last=max(c,key=lambda x:pos[x,mo[x]]);cut=[x for x in c if out[x]!=mo[x]];w=sum(len(V[x])-o[x][mo[x]] for x in c);W+=w
            if len(cut)==1 and cut[0]==last:
                y=mo[last];z=V[y];OB+=o[last][mo[last]]
                while y!=last: t=mo[y];z+=V[t][o[y][t]:];y=t
                N0.append(z);NN+=len(z)
            else:
                s=[o[x][mo[x]] for x in cut];ch=sum(s)-max(s);oth+=[V[x] for x in c];info.append((w,o[last][mo[last]],len(cut),ch))
        key=tuple(sorted(info));e=2*G-NN
        if key not in best or e>best[key][0]: best[key]=(e,N0,oth,G,W,OB)
    out=[]
    for key,(e,N0,oth,G,W,OB) in best.items():
        p0=opt(N0);p1=opt(N0+oth)
        T=sum(2*a[0]+a[3] for a in key);S=sum(2*a[0]+min(a[3],a[0]) for a in key);M=sum(2*a[0]+min(a[3],max(a[0],a[1])) for a in key)
        out.append((key,G,W,e-p0-T,e-p0-S,e-p0-M,e-p1-T,e-p1-S,e-p1-M))
    return out
if __name__=='__main__':
    rnd=random.Random(5);U='ABCDEFGH'
    word=lambda n:''.join(rnd.choice(U) for _ in range(n))
    print('gadget | (w,oD,m,charge) | G | excess against N0: theorem, SHARP, SHARPmax | against N0+D: theorem, SHARP, SHARPmax')
    for w,o2 in ((6,7),(8,14),(12,22),(12,18),(16,30)):
        root='abcdefghijklmnop'[:w];R=lambda s,e:''.join(root[i%w] for i in range(s,e))
        e1=o2+1;s1=R(0,e1);s2=R(1,e1+1);s3=R(w-1,e1+w-1);A=[s1,s2,s3]
        for which in (0,1):
          for tail in ('','hid'):
            g=word(o2)
            if which==0: # X0 -> s1 -> X : X0 ends with prefix of s1 (len o1=e1-1), X starts with suffix of s1 (len o2)
                a=R(0,e1-1);b=R(1,e1);ph=e1-1
            else:
                a=R(1,e1);b=R(w,e1+w-1);ph=e1
            V=A+[g+a+'X'+g+a,b+g+'Y'+b+g]
            if tail: # q continues X0's end inside the D-run so that D is hidden at X0 -> q
                kq=min(o2,w+o2+3-w)  # overlap length
                q=R(ph-2,ph+w+2)+word(6); V=V+[q]
            try:
                for r in runs(V,4000,rnd):
                    if any(a[3]>max(a[0],a[1]) for a in r[0]): print((w,o2,which,tail),*r)
            except AssertionError: print((w,o2,which,tail),'substring')
