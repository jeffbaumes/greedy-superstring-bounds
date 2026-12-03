from hit import parse,build
bl=[b for b in parse('open.db') if b['host'] in('ABB','AABAB')][:2]
def rle(s):
    return '|'.join(str(len(x)) for x in s.split('1'))
for b in bl:
    print(b['host'],b['al'],b['S'])
    for P in (1200,20000):
        V,H=build(b,2,P);m=len(b['S'])
        for i,x in enumerate(V):
            for j,y in enumerate(V):
                if i!=j and x in y: print(P,(i//m,i%m),'in',(j//m,j%m),rle(x),'IN',rle(y))
