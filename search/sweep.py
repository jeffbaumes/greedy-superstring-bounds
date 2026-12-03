import itertools,sys
# words starting with a common letter and ending with a private one; args: T alphabet
T=int(sys.argv[1]);al=sys.argv[2]
for w in itertools.product(al,repeat=T):
    w=''.join(w)
    if w[0] not in 'AC' or w[-1] not in 'BD': continue
    if 'C' in al and ('C' not in w): continue
    if 'D' in al and ('D' not in w or w.find('D')<w.find('B')): continue
    print(w)
