// Compare adversarial GREEDY and adversarial TGREEDY (all tie-breaks, exact DFS+memo) on small word sets; OPT exact.
// Hill-climbs max of (greedy - tgreedy)/OPT  or greedy/tgreedy. Discovery tool for runs TGREEDY cannot follow.
#include <bits/stdc++.h>
using namespace std; mt19937 rng; typedef vector<string> VS;
int ov(const string&a,const string&b){for(int l=min(a.size(),b.size())-1;l>0;l--)if(a.compare(a.size()-l,l,b,0,l)==0)return l;return 0;}
int n;int o[12][12];int L;long nodes;
// state: perm partial: nxt. greedy: choose all max-overlap valid pairs. minimise total overlap (adversary).
map<vector<signed char>,int> memo;
int dfsG(vector<signed char>&nx,vector<signed char>&hd /*path id*/ ){ // returns min further overlap
  auto it=memo.find(nx);if(it!=memo.end())return it->second;if(++nodes>200000)return 0;
  vector<int>hasin(n,0);for(int i=0;i<n;i++)if(nx[i]>=0)hasin[nx[i]]=1;int best=0;
  auto endof=[&](int s){while(nx[s]>=0)s=nx[s];return s;};
  for(int i=0;i<n;i++)if(nx[i]<0)for(int j=0;j<n;j++)if(!hasin[j]&&endof(j)!=i)best=max(best,o[i][j]);
  if(best==0)return memo[nx]=0;int r=1e9;
  for(int i=0;i<n;i++)if(nx[i]<0)for(int j=0;j<n;j++)if(!hasin[j]&&endof(j)!=i&&o[i][j]==best){nx[i]=j;r=min(r,best+dfsG(nx,hd));nx[i]=-1;}
  return memo[nx]=r;}
int greedyMin(){memo.clear();vector<signed char>a(n,-1),b;return dfsG(a,b);}
// stage 1 of TGREEDY with cycles; collect all reachable closed cycle sets (as list of paths first..last). 
map<vector<signed char>,int> m1;
int ovT[12][12];
int tg2(const vector<pair<int,int>>&T){ // greedy min-overlap on paths
  int k=T.size();int so[12][12];memcpy(so,o,sizeof o);int sn=n;int t[12][12];for(int i=0;i<k;i++)for(int j=0;j<k;j++)t[i][j]=so[T[i].second][T[j].first];
  memcpy(o,t,sizeof t);n=k;auto sm=memo;memo.clear();vector<signed char>a(k,-1),b;int r=dfsG(a,b);memo=sm;memcpy(o,so,sizeof o);n=sn;return r;}
set<pair<vector<signed char>,vector<pair<int,int>>>> seen;
int selfo[12];
int dfsT(vector<signed char>&nx,vector<pair<int,int>>&T){ // nx = -2 for closed strings' last; min total overlap (stage1 without closing + stage2)
  if(++nodes>200000)return 0;
  vector<int>hasin(n,0);for(int i=0;i<n;i++)if(nx[i]>=0)hasin[nx[i]]=1;vector<char>closed(n,0);for(auto&p:T){int s=p.first;while(1){closed[s]=1;hasin[s]=1;if(nx[s]<0)break;s=nx[s];}}
  int best=-1;auto endof=[&](int s){while(nx[s]>=0)s=nx[s];return s;};
  for(int i=0;i<n;i++)if(nx[i]==-1&&!closed[i])for(int j=0;j<n;j++)if(!hasin[j]){best=max(best,o[i][j]);}
  if(best<0)return tg2(T);
  int r=1e9;for(int i=0;i<n;i++)if(nx[i]==-1&&!closed[i])for(int j=0;j<n;j++)if(!hasin[j]&&o[i][j]==best){
    if(endof(j)==i){T.push_back({j,i});r=min(r,dfsT(nx,T));T.pop_back();}
    else{nx[i]=j;r=min(r,best+dfsT(nx,T));nx[i]=-1;}}
  return r;}
int optOv(){vector<vector<int>>d(1<<n,vector<int>(n,-1));for(int i=0;i<n;i++)d[1<<i][i]=0;int r=0;for(int m=1;m<1<<n;m++)for(int i=0;i<n;i++)if(d[m][i]>=0){if(m==(1<<n)-1)r=max(r,d[m][i]);for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+o[i][j]);}return r;}
struct R{int G,TG,O,W;};
int cover(){ // min cycle cover weight, self edges with proper self overlap (o[i][i] holds it): DP over subsets of ends
  vector<int>d(1<<n,-1);d[0]=0;for(int m=0;m<(1<<n);m++)if(d[m]>=0){int i=__builtin_popcount(m);if(i==n)continue;for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j]=max(d[m|1<<j],d[m]+o[i][j]);}return d[(1<<n)-1];}
R ev(VS&v){n=v.size();L=0;for(auto&s:v)L+=s.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)o[i][j]=ov(v[i],v[j]);
  nodes=0;int g=greedyMin();nodes=0;vector<signed char>nx(n,-1);vector<pair<int,int>>T;int t=dfsT(nx,T);return {L-g,L-t,L-optOv(),L-cover()};}
bool okset(VS&v){for(size_t i=0;i<v.size();i++)for(size_t j=0;j<v.size();j++)if(i!=j&&v[j].find(v[i])!=string::npos)return false;return true;}
int main(int c,char**a){double secs=atof(a[1]);rng.seed(atoi(a[2]));int mode=atoi(a[3]),mn=atoi(a[4]),ml=atoi(a[5]),al=atoi(a[6]);double gb=-1;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto rs=[&]{string s;int l=2+rng()%(ml-1);while(l--)s+='a'+rng()%al;return s;};
 while(el()<secs){VS v;do{v.clear();int k=3+rng()%(mn-2);while(k--)v.push_back(rs());}while(!okset(v));
  auto f=[&](VS&v){R r=ev(v);if(mode==0)return (double)(r.G-r.TG)/r.O;if(mode==1)return (double)r.G/r.TG;if(mode==5)return (double)(r.G-r.O)/r.W;if(mode==6)return (double)(r.G-r.O)/r.W+2.0*(r.G-r.TG)/r.W;if(mode==3)return (double)r.G/r.O+(double)(r.G-r.TG)/r.O;if(mode==4)return (double)r.G/r.O+3.0*(r.G-r.TG)/r.O;return (double)r.G/r.O;};
  double cur=f(v),best=cur;VS bv=v;
  for(int it=0;it<3000&&el()<secs;it++){double Tm=0.05*(1-it/3000.)+1e-6;VS y=v;int z=rng()%6;int i=rng()%y.size();string&s=y[i];
   if(z==0&&y.size()<(size_t)mn)y.push_back(rs());else if(z==1&&y.size()>3)y.erase(y.begin()+i);else if(z==2)s[rng()%s.size()]='a'+rng()%al;else if(z==3&&(int)s.size()<ml){if(rng()%2)s+='a'+rng()%al;else s=string(1,'a'+rng()%al)+s;}else if(z==4&&s.size()>2){if(rng()%2)s.pop_back();else s.erase(0,1);}else s=rs();
   if(!okset(y))continue;double q=f(y);if(q>=cur||exp((q-cur)/Tm)*4294967295.>rng()){cur=q;v=y;if(q>best+1e-9){best=q;bv=y;}}}
  if(best>gb+1e-9){gb=best;R r=ev(bv);printf("%.4f W=%d (G-O)/W=%.3f (TG-O)/W=%.3f G=%d TG=%d OPT=%d  G/O=%.3f TG/O=%.3f :",gb,r.W,(r.G-r.O)/(double)r.W,(r.TG-r.O)/(double)r.W,r.G,r.TG,r.O,r.G/(double)r.O,r.TG/(double)r.O);for(auto&s:bv)printf(" %s",s.c_str());puts("");fflush(stdout);}}
}
