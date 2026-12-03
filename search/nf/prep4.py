s=open('nf4.cpp').read()
if 'LF*W' not in s:
    s=s.replace('LC=(ll)(0.5*W*P);','LC=(ll)(LF*W*P);').replace('static double MU=0.3;static int KT=2;','static double MU=0.3,LF=0.5;static int KT=2;')
    s=s.replace('T0=0.02*exp(U()*log(6.));','T0=0.02*exp(U()*log(6.));KT=U()<0.6?2:3+R(2);LF=(U()<0.5?0.5:0.25+0.3*U())*2/KT;if(U()<0.15)MU=0;else MU=0.15+0.3*U();')
    open('nf4.cpp','w').write(s)
import random,re,sys
from math import gcd
from functools import reduce
import hosts as H
L=lambda f:[l.strip() for l in open(f)]
cnt=lambda h:len(re.findall('[ABCD]',h)); z=lambda h:len(re.findall('[xyuv]',h))
sc=lambda h:re.sub(r'([ABCD])(?!\d)',r'\g<1>2',h)
J=[];s1=L('h_s1.txt');s2=L('h_s2.txt');common=lambda h:any(c in h for c in 'AC')
J+=[(60,h) for h in s1 if cnt(h)==5 and common(h)]
J+=[(60,h) for h in s1 if cnt(h) in(3,4)]+[(60,sc(h)) for h in s1 if cnt(h)in(3,4)]
p2=[]
for h in s2:
    c,q=cnt(h),z(h)
    if (c,q) in((2,1),(2,2),(3,1),(3,2),(4,1),(5,1)): p2.append((45,h))
    if (c,q) in((2,1),(2,2),(3,1)): p2.append((45,sc(h)))
random.seed(3);random.shuffle(p2);J+=p2
def toks(n): return [l+(str(w) if w>1 else '') for l in 'ABCD' for w in range(1,n+1)]
wt=lambda w:[int(k[1:]) if len(k)>1 else 1 for k in w]
p3=[]
for T,mw in((3,4),(4,2)):
    for w in H.gen(toks(mw),T,lambda w:reduce(gcd,wt(w))==1 and max(wt(w))>1 and any(k[0] in 'AC' for k in w)):
        p3.append((30,''.join(w)))
random.shuffle(p3);J+=p3[:900]
J+=[(60,h) for h in s1 if cnt(h)==6 and common(h) and not('C' in h and 'D' in h)]
J+=[(90,h) for h in L('h_s4.txt') if len(h)==7]
open('jobs4.txt','w').write(''.join(f'{t} {h}\n' for t,h in J));print(len(J),len(p2),len(p3),sum(t for t,_ in J)/4/3600)
