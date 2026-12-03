from hit import parse,build,hostidx,ovs
b=parse('v1.db')[0];m=len(b['S']);r=4;P=20000
host=hostidx(b['host']);T=len(host);al=b['al'];E=r+2
val=lambda t,i:t[0]*P+t[1]*E+t[2]*i
def hg(bb,t):
    while t<0:t+=T;bb-=1
    while t>=T:t-=T;bb+=1
    return val(al[host[t]],bb)
G=[]
for i in range(1,r+1):
    for s,n,L,R in b['S']:
        g=[hg(i,s+q) for q in range(n)];G.append((max(0,min(val(L,i),hg(i,s-1)-1)),g,max(0,min(val(R,i),hg(i,s+n)-1))))
def ovl(a,c):
    k,l=len(a[1]),len(c[1])
    for j in range(min(k,l),-1,-1):
        if j==k:
            if not c[0]<=a[0]: continue
        elif not c[0]<=a[1][k-j-1]-1: continue
        if j==l:
            if not a[2]<=c[2]: continue
        elif not a[2]<=c[1][j]-1: continue
        if a[1][k-j:]!=c[1][:j]: continue
        return c[0]+a[2]+1+sum(c[1][:j])
    return min(a[2],c[0])
V,H=build(b,r,P)
S=['0'*L+'1'+''.join('0'*(x-1)+'1' for x in g)+'0'*R for L,g,R in G]
print('strings equal',S==V);
def kmp(a,c):
    for l in range(min(len(a),len(c))-1,0,-1):
        if a.endswith(c[:l]): return l
    return 0
O=ovs(V);bad=0
for x in range(len(V)):
    for y in range(len(V)):
        if x!=y and O[x][y]!=ovl(G[x],G[y]):
            bad+=1
            if bad<6: print((x//m,x%m),(y//m,y%m),'kmp',O[x][y],'gap',ovl(G[x],G[y]),G[x],G[y])
print('mismatch',bad)
