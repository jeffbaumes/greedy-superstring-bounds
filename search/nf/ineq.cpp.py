s=open('gvt.cpp').read()
s=s.replace('struct R{int G,TG,O;};','''struct R{int G,TG,O,W;};
int cover(){ // min cycle cover weight, self edges with proper self overlap (o[i][i] holds it): DP over subsets of ends
  vector<int>d(1<<n,-1);d[0]=0;for(int m=0;m<(1<<n);m++)if(d[m]>=0){int i=__builtin_popcount(m);if(i==n)continue;for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j]=max(d[m|1<<j],d[m]+o[i][j]);}return d[(1<<n)-1];}''')
s=s.replace('return {L-g,L-t,L-optOv()};','return {L-g,L-t,L-optOv(),L-cover()};')
s=s.replace('if(mode==1)return (double)r.G/r.TG;','if(mode==1)return (double)r.G/r.TG;if(mode==5)return (double)(r.G-r.O)/r.W;if(mode==6)return (double)(r.G-r.O)/r.W+2.0*(r.G-r.TG)/r.W;')
s=s.replace('printf("%.4f G=%d TG=%d OPT=%d ','printf("%.4f W=%d (G-O)/W=%.3f (TG-O)/W=%.3f G=%d TG=%d OPT=%d ').replace('",gb,r.G,r.TG,r.O,','",gb,r.W,(r.G-r.O)/(double)r.W,(r.TG-r.O)/(double)r.W,r.G,r.TG,r.O,')
open('ineq.cpp','w').write(s)
