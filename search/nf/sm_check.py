# Independent check (gadget.py code) of the step-level counterexamples to (SM) found by thm7.cpp, and of the proved bound on them.
from gadget import *
for s in ("abcdefabc bcdefabcde defabcdef defdfddfbcdefabcddefdfddfbcdefabc defabcdedefdfddfedefabcdedefdfddf fdaaaadc dbeffaeeffabc defffafd",
          "abcdefabcd bcdefabcdef defabcdefa cbacacabbbcdefabcdccbacacabbbcdefabcd defabcdefcbacacabbbdefabcdefcbacacabb ddbcdefbcdefacdbcdefbcdef abcdaebfedab abcdecbcdefabfcbcdecbcdefa"):
    V=s.split();H=opt(V);print(len(V),'strings, OPT',H)
    for r in sorted(runs(V,6000,random.Random(1)),key=lambda r:-r[8])[:3]:
        key,G,W=r[:3];print('  cycles (w,oD,m,charge)',key,'G',G,'W',W,'| vs N0: thm,SHARP,SM-type',r[3:6],'| vs N0+D:',r[6:],'| 2G-5*OPT',2*G-5*H,'2G-OPT-... slack of final 5/2 ratio',round(G/H,3))
