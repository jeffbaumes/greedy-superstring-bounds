# Independent evaluation of a block: exact greedy on bases with in-block-first structure, plus REAL string greedy.
import sys; sys.path.insert(0,'/home/jeff/code/superstring')
from verify import cyc_kmers, greedy, trail_pref, check_superstring
from shibata_v1 import euler_superstring
def per(w,s,n): return ''.join(w[(s+i)%len(w)] for i in range(n))
def build(k,cyc,t):
    """cyc: list of (word with 'B', base string of length k-1)"""
    d=k-1;S=[];walks=[]
    for i in range(t):
        b=chr(0x100+i)
        for w,base in cyc:
            st=[s for s in range(len(w)) if per(w,s,d)==base][0]
            W=per(w,st,len(w)+d).replace('B',b); walks.append(W)
            S+=cyc_kmers(w.replace('B',b),k)
    return S,walks
def run(k,cyc,t,extra_pairs):
    """extra_pairs: list of (x,y,same_block_shift): prefer walk x of block i -> walk y of block i+shift"""
    S,walks=build(k,cyc,t); m=len(cyc)
    assert len(set(S))==len(S)
    base=trail_pref(walks,k); km=lambda w:(w[:k],w[-k:])
    ex={}
    for rank,(x,y,sh) in enumerate(extra_pairs):
        for i in range(t):
            if 0<=i+sh<t: ex[(km(walks[m*i+x])[1],km(walks[m*(i+sh)+y])[0])]=len(extra_pairs)-rank
    pref=lambda a,b:100*base(a,b)+ex.get((a,b),0)
    g,_=greedy(S,pref); check_superstring(S,g)
    h=euler_superstring(S,k); check_superstring(S,h)
    return len(S),len(g),len(h)
if __name__=='__main__':
    for k,cyc in ((9,[('aacbaaccB','Baacbaac'),('Baacc','ccBaaccB')]),
                  (8,[('abczabcB','Babczab'),('Babc','bcBabcB')]),
                  (10,[('abcdzabcdB','dBabcdzab'),('Babcd','bcdBabcdB')]),
                  ):
        for t in (3,6): print(k,t,run(k,cyc,t,[(0,1,0)]))
