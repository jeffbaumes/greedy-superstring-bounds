# Parse hits.db blocks; exact check on real binary strings (small P), greedy with planned tie preference; TGREEDY adversarial estimate.
import sys,re,random
def parse(fn):
    out=[];cur=None
    for l in open(fn):
        if l.startswith('score='):
            m=re.match(r'score=(-?[\d.]+) host=(\S+) W=(\S+) al=(.*)',l)
            al=[tuple(map(int,x.split(','))) for x in re.findall(r'\(([^)]*)\)',m[4])]
            cur=dict(score=float(m[1]),host=m[2],W=float(m[3]),al=al,S=[]);out.append(cur)
        elif '|' in l and '[' in l:
            m=re.match(r'\s+\d+ \[(-?\d+),(-?\d+),(-?\d+) \|.*\| (-?\d+),(-?\d+),(-?\d+)\] s=(\d+) n=(\d+)',l)
            g=list(map(int,m.groups()));cur['S'].append((g[6],g[7],g[0:3],g[3:6]))
        elif 'merges' in l: cur['merges']=l
    return out
def hostidx(h):
    ix={};r=[]
    for c in re.sub(r'\d','',h):
        ix.setdefault(c,len(ix));r.append(ix[c])
    return r
def build(b,r,P,E=1):
    host=hostidx(b['host']);T=len(host);al=b['al']
    val=lambda t,i:t[0]*P+t[1]*E*(r+2)+t[2]*i   # e-steps dominate f-steps
    def hg(bb,t):
        while t<0:t+=T;bb-=1
        while t>=T:t-=T;bb+=1
        return val(al[host[t]],bb)
    V=[]
    for i in range(1,r+1):
        for s,n,L,R in b['S']:
            g=[hg(i,s+q) for q in range(n)]
            l=max(0,min(val(L,i),hg(i,s-1)-1));rr=max(0,min(val(R,i),hg(i,s+n)-1))
            V.append('0'*l+'1'+''.join('0'*(x-1)+'1' for x in g)+'0'*rr)
    H='0'*hg(0,T-1)+'1' if False else ''
    H=''.join('0'*(hg(i,t)-1)+'1' for i in range(0,r+3) for t in range(T))
    return V,H
def ovs(V):
    def ov(a,b):
        # KMP border of b+#+a
        s=b+'#'+a;pi=[0]*len(s)
        for i in range(1,len(s)):
            k=pi[i-1]
            while k and s[i]!=s[k]:k=pi[k-1]
            pi[i]=k+(s[i]==s[k])
        k=pi[-1]
        if k==len(b) : k=len(b) # substring, excluded elsewhere
        return k
    return [[ov(a,b) if a is not b else -1 for b in V] for a in V]
def greedy(O,N,pr):
    nx=[-1]*N;pv=[-1]*N;fst=list(range(N));lst=list(range(N));tot=0;tr=[]
    ed=sorted(((O[a][b],pr(a,b),a,b) for a in range(N) for b in range(N) if a!=b),reverse=True)
    for o,p,a,b in ed:
        if nx[a]>=0 or pv[b]>=0 or fst[a]==b: continue
        nx[a]=b;pv[b]=a;s=fst[a];e=lst[b];lst[s]=e;fst[e]=s;tot+=o;tr.append((a,b,o))
    return tot,tr
def tgreedy(O,selfO,N,pr):
    nx=[-1]*N;pv=[-1]*N;fst=list(range(N));lst=list(range(N));tot=0;T=[]
    ed=sorted(((O[a][b] if a!=b else selfO[a],pr(a,b),a,b) for a in range(N) for b in range(N)),reverse=True)
    for o,p,a,b in ed:
        if nx[a]!=-1 or pv[b]!=-1: continue
        if fst[a]==b: T.append((b,a));nx[a]=-2;pv[b]=-2;continue
        nx[a]=b;pv[b]=a;s=fst[a];e=lst[b];lst[s]=e;fst[e]=s;tot+=o
    k=len(T);O2=[[O[T[i][1]][T[j][0]] if i!=j else -1 for j in range(k)] for i in range(k)]
    # stage-2 ties: same priorities on end/start
    t2,_=greedy(O2,k,lambda i,j:pr(T[i][1],T[j][0]))
    return tot+t2
def selfov(V):
    r=[]
    for s in V:
        pi=[0]*len(s)
        for i in range(1,len(s)):
            k=pi[i-1]
            while k and s[i]!=s[k]:k=pi[k-1]
            pi[i]=k+(s[i]==s[k])
        r.append(pi[-1])
    return r
def anneal(fun,m,its,seed=0):
    rnd=random.Random(seed);cls=lambda d:0 if d==0 else 1 if d==1 else 2 if d==-1 else 3
    pr=[[[rnd.random() for _ in range(4)] for _ in range(m)] for _ in range(m)]
    f=lambda a,b:pr[a%m][b%m][cls(b//m-a//m)]
    cur=fun(f);best=cur
    for it in range(its):
        i,j,k=rnd.randrange(m),rnd.randrange(m),rnd.randrange(4);old=pr[i][j][k];pr[i][j][k]=rnd.random()
        v=fun(f)
        if v<=cur or rnd.random()<0.02:cur=v;best=min(best,v)
        else:pr[i][j][k]=old
    return best
if __name__=='__main__':
    bl=parse(sys.argv[1]);P=int(sys.argv[2]);r=int(sys.argv[3]);its=int(sys.argv[4]);mn=float(sys.argv[5]) if len(sys.argv)>5 else 0
    for b in bl:
        if b['score']<mn: continue
        V,H=build(b,r,P);assert all(v in H for v in V)
        sub=sum(1 for i,a in enumerate(V) for j,c in enumerate(V) if i!=j and a in c)
        O=ovs(V);so=selfov(V);L=sum(map(len,V));m=len(b['S']);N=len(V)
        g=L-anneal(lambda f:greedy(O,N,f)[0],m,its);t=L-anneal(lambda f:tgreedy(O,so,N,f),m,its)
        u=b['W']*P*r
        print(f"{b['host']:12s} claimed {b['score']:.4f} m={m} sub={sub} greedy/|H|={g/len(H):.4f} greedy/(W P r)={g/u:.4f} tgreedy/(W P r)={t/u:.4f}",flush=True)
