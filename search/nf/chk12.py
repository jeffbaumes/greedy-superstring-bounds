# Independent expansion of nf12 instances: every string checked inside H, overlaps compared with a re-implementation-free brute force on the real strings.
import sys,re
from hit import hostidx
def parse(fn):
    out=[];cur=None
    for l in open(fn):
        if l.startswith('score='):
            m=re.match(r'score=(-?[\d.]+) host=(\S+) W=(\S+) al=(.*)',l);cur=dict(score=float(m[1]),host=m[2],W=float(m[3]),al=[tuple(map(int,x.split(','))) for x in re.findall(r'\(([^)]*)\)',m[4])],S=[]);out.append(cur)
        elif 'FILLER' in l: cur['S'].append((int(re.search(r'pos=(\d+)',l)[1]),-1,None,None))
        elif '|' in l and '[' in l:
            g=list(map(int,re.match(r'\s+\d+ \[(-?\d+),(-?\d+),(-?\d+) \|.*\| (-?\d+),(-?\d+),(-?\d+)\] s=(\d+) n=(\d+)',l).groups()));cur['S'].append((g[6],g[7],g[0:3],g[3:6]))
        elif 'merges' in l: cur['merges']=[tuple(map(int,x)) for x in re.findall(r'(\d+)\.(\d+)>(\d+)\.(\d+):',l)];cur['mv']=[float(x) for x in re.findall(r':(-?\d+\.\d+)',l)]
    return out
def host(h): return hostidx(re.sub(r'\d','',h)) if False else None
def idx(h):
    ix={};r=[]
    for t in re.findall(r'[A-Za-z]\d?',h): ix.setdefault(t,len(ix));r.append(ix[t])
    return r
def build(b,r,P,E):
    hst=idx(b['host']);T=len(hst);al=[a if len(a)==4 else a+(0,) for a in b['al']]
    nfil=sum(s[1]<0 for s in b['S']);Q=max(1,nfil);QQ=Q*(r+1) if nfil else 1
    P-=P%QQ;E-=E%QQ;assert E>=QQ*(r+3),'E too small'   # all gap runs are multiples of every root length, so roots never break an overlap
    val=lambda t,i:t[0]*P+t[1]*E+t[2]*QQ*i
    roots={}
    def root(t,bb):
        k=(0,0) if t==0 else (2,0) if t==2 else (t,bb)
        if k not in roots: roots[k]=len(roots)
        base=0x1000+roots[k]*64
        q=Q if t in(1,3) else QQ
        if t in(0,2): base=0x100 if t==0 else 0x400
        return [chr(base+i) for i in range(q)]
    def run(t,bb,ln,ph=0):
        R=root(t,bb);return ''.join(R[(ph+i)%len(R)] for i in range(ln))
    def gap(bb,t):
        while t<0:t+=T;bb-=1
        while t>=T:t-=T;bb+=1
        a=al[hst[t]];return val(a,bb),a[3],bb,t
    priv={ (s[0]) for s in b['S'] if s[1]<0 and al[hst[s[0]]][3] in (1,3)}
    V=[];cnt={}
    for i in range(1,r+1):
        for s,n,L,R in b['S']:
            if n<0:
                g,t,bb,_=gap(i,s)
                if t in(0,2): g=max(val(a,x) for a in al if a[3]==t for x in range(0,r+2))
                k=(t,bb if t in(1,3) else 0);cnt[k]=cnt.get(k,0)+1
                V.append(run(t,bb,g+1,cnt[k]-1));continue  # one longer than any closed gap of its type
            g0,t0,b0,_=gap(i,s-1);g1,t1,b1,_=gap(i,s+n)
            l=max(0,min(val(L,i),g0-1));rr=max(0,min(val(R,i),g1-1))
            x=run(t0,b0,g0)[g0-l:]+'1'
            for q in range(n):
                g,t,bb,_=gap(i,s+q);x+=run(t,bb,g)+'1'
            V.append(x+run(t1,b1,rr))
    H=''
    for i in range(0,r+3):
        for t in range(T):
            g,ty,bb,_=gap(i,t);ext=0
            if t in priv: ext=2*Q # longer host gap: no string contains it closed. lengthen by whole periods
            H+=run(ty,bb,g+ext)+'1'
    extra=''.join(run(t,0,max(val(a,x) for a in al if a[3]==t for x in range(0,r+2))+Q*(r+1))+'1' for t in (0,2) if any(s[1]<0 and al[hst[s[0]]][3]==t for s in b['S']))
    return V,H+extra
def ovmat(V):
    def ov(a,b):
        s=list(b)+['#']+list(a);pi=[0]*len(s)
        for i in range(1,len(s)):
            k=pi[i-1]
            while k and s[i]!=s[k]:k=pi[k-1]
            pi[i]=k+(s[i]==s[k])
        return pi[-1]
    return [[ov(a,b) if i!=j else -1 for j,b in enumerate(V)] for i,a in enumerate(V)]
if __name__=='__main__':
    P,E,r=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]);bl=parse(sys.argv[1])
    for b in bl[:int(sys.argv[5]) if len(sys.argv)>5 else 5]:
        V,H=build(b,r,P,E);N=len(V);m=len(b['S']);O=ovmat(V)
        inn=sum(v in H for v in V);sb=[(i,j) for i in range(N) for j in range(N) if i!=j and V[i] in V[j]]
        bad=0
        for (a,i,c,j),v in zip(b['merges'],b['mv']):
            if a<r and c<r:
                o=O[a*m+i][c*m+j]/P
                if not (v-0.03<=o<=v*(1+19*E/P)+0.1): bad+=1;print('   mismatch',a,i,c,j,'engine',v,'real',round(o,3))
        G=sum(map(len,V));nx=[-1]*N;pv=[-1]*N;fs=list(range(N));ls=list(range(N))
        pl={}
        for k,(a,i,c,j) in enumerate(b['merges']): pl.setdefault((i,j,0 if a==c else 1 if c==a+1 else 2 if c==a-1 else 3),k)
        ed=sorted((( -round(O[x][y]/(P*0.02)) if len(sys.argv)>6 else -O[x][y]),pl.get((x%m,y%m,(0 if x//m==y//m else 1 if y//m==x//m+1 else 2 if y//m==x//m-1 else 3)),9999),-O[x][y],x,y) for x in range(N) for y in range(N) if x!=y)
        for _,_,o,x,y in ed:
            if nx[x]>=0 or pv[y]>=0 or fs[x]==y: continue
            nx[x]=y;pv[y]=x;s=fs[x];e=ls[y];ls[s]=e;fs[e]=s;G+=o
        print(b['host'],'claimed',b['score'],'in H',inn,'/',N,'substrings',len(sb),sb[:3],'merge mismatches',bad,'greedy/(W P r)=%.3f'%(G/(b['W']*P*r)),'|H|/(W P r)=%.3f'%(len(H)/(b['W']*P*(r+3))))
