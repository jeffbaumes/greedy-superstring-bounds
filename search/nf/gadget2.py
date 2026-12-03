# Open-class two-cut gadget: D = {s1,s2,s3}, X0 -> s2 -> X, s3 -> s1 made last, link X -> X0 rejected.
from gadget import *
rnd=random.Random(7);U='ABCDEFGH';word=lambda n:''.join(rnd.choice(U) for _ in range(n))
import string
print('w,(a),(e),hid | (w,oD,m,charge) | G W | excess vs N0: theorem SHARP SHARPmax | vs N0+D: theorem SHARP SHARPmax')
best={}
def test(w,a,e,hid):
    root=(string.ascii_lowercase+string.digits)[:w];R=lambda s,t:''.join(root[i%w] for i in range(s,t))
    S=[R(a[i],e[i]) for i in range(3)];o1=e[0]-a[1];o2=e[1]-a[2];oD=e[2]-a[0]-w
    g=word(max(o1,o2)+hid[2]);x=R(a[1],e[0]);z=R(a[2],e[1])
    V=S+[g+x+'X'+g+x,z+g+'Y'+z+g]
    if hid[0]: V.append(R(e[0]-hid[1],e[0]+w+hid[0])+word(5))   # q after X0, D hidden at the junction
    try: res=runs(V,1500,rnd)
    except AssertionError: return
    for r in res:
        if any(t[3]>max(t[0],t[1]) for t in r[0]):
            print(w,a,e,hid,*r)
for w,d in ((6,2),(8,3),(12,5),(16,7)):
    e1=2*w-d-1; a=(0,1,1+d); e=(e1,e1+d,e1+d+1)
    for dd in (0,1,2):
        test(w,a,(e[0]+dd,e[1]+dd,e[2]+dd),(0,0,0))
        for h in range(1,w):
            test(w,a,(e[0]+dd,e[1]+dd,e[2]+dd),(h,min(w+dd,e[0]-a[1]),0))
