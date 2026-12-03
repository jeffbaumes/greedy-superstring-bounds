// Coupled greedy / MGREEDY (same edge order). Checks Theorem 1 and claims; attacks JM (coupled O_M) when some cycle has >=2 rejected edges.
#include <bits/stdc++.h>
using namespace std; mt19937 rng; typedef vector<string> VS;
int ov(const string&a,const string&b){for(int l=min(a.size(),b.size())-1;l>0;l--)if(a.compare(a.size()-l,l,b,0,l)==0)return l;return 0;}
int n,o[14][14],L; VS cur_;
int optOv(){static int d[1<<12][12];int F=1<<n;for(int m=0;m<F;m++)for(int i=0;i<n;i++)d[m][i]=-1;for(int i=0;i<n;i++)d[1<<i][i]=0;int r=0;for(int m=1;m<F;m++)for(int i=0;i<n;i++)if(d[m][i]>=0){if(m==F-1)r=max(r,d[m][i]);for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+o[i][j]);}return r;}
struct Res{int G,W,OM,OB,maxm,multi,A,viol,OB2=0;};
Res run(int tiePref){ // random tie order; greedy-chosen edges moved first inside a tie class by construction of a run
  // 1. random greedy run
  vector<array<int,4>>ed;for(int i=0;i<n;i++)for(int j=0;j<n;j++)ed.push_back({-o[i][j],(int)(rng()%100000),i,j});sort(ed.begin(),ed.end());
  vector<int>out(n,-1),in(n,-1),fst(n),lst(n);iota(fst.begin(),fst.end(),0);lst=fst;set<pair<int,int>>GE;int tot=0;
  for(auto&e:ed){int a=e[2],b=e[3];if(out[a]>=0||in[b]>=0||fst[a]==b)continue;out[a]=b;in[b]=a;tot+=o[a][b];GE.insert({a,b});int s=fst[a],t=lst[b];lst[s]=t;fst[t]=s;}
  // 2. order: scanning order ed reproduces greedy already (scan order). M uses the same order.
  map<pair<int,int>,int>pos;for(size_t i=0;i<ed.size();i++)pos[{ed[i][2],ed[i][3]}]=i;
  vector<int>mo(n,-1),mi(n,-1);for(auto&e:ed){int a=e[2],b=e[3];if(mo[a]>=0||mi[b]>=0)continue;mo[a]=b;mi[b]=a;}
  Res r{L-tot,L,0,0,0,0,0,0};vector<int>cyc(n,-1);int nc=0;vector<int>rej,od,fpos,isB,fy,fb;
  for(int i=0;i<n;i++)if(cyc[i]<0){int x=i,sr=0,mr=0,mn=1e9,last=-1;int y=-1,b=-1;while(cyc[x]<0){cyc[x]=nc;r.W-=o[x][mo[x]];int p=pos[{x,mo[x]}];if(p>last){last=p;mn=o[x][mo[x]];}if(!GE.count({x,mo[x]})){mr++;sr+=o[x][mo[x]];y=x;b=mo[x];}x=mo[x];}
    r.OM+=mn;if(mr>1)r.OB2+=sr;else if(pos[{y,b}]==last)r.OB2+=mn;rej.push_back(mr);od.push_back(mn);fy.push_back(y);fb.push_back(b);fpos.push_back(pos[{y,b}]);isB.push_back(pos[{y,b}]==last);r.maxm=max(r.maxm,mr);if(mr>1)r.multi++;nc++;}
  if(r.maxm==1){ // claims A,B,C : E2 edges in order
    vector<int>touch(nc,0);for(auto&e:ed){int a=e[2],b=e[3];if(!GE.count({a,b})||mo[a]==b)continue;int D=cyc[a],E=cyc[b];int p=pos[{a,b}];
      if(!(fpos[D]<p||fpos[E]<p))r.viol|=1; // claim A
      for(int z:{D,E})if(fpos[z]<p&&!touch[z]&&!isB[z])r.viol|=2; // claim B
      for(int z:{D,E})if(!touch[z]&&!isB[z]){int q=z==D?E:D;if(!(isB[q]||touch[q]))r.viol|=4;} // claim C: partner already in N
      if(!isB[D]&&!touch[D]){} touch[D]=touch[E]=1;}
    for(int z=0;z<nc;z++){if(isB[z])r.OB+=od[z];else r.A++;}}
  return r;}
bool okset(VS&v){for(size_t i=0;i<v.size();i++)for(size_t j=0;j<v.size();j++)if(i!=j&&v[j].find(v[i])!=string::npos)return false;return true;}
int main(int c,char**a){double secs=atof(a[1]);rng.seed(atoi(a[2]));int mn=atoi(a[3]),ml=atoi(a[4]),al=atoi(a[5]);int mode=atoi(a[6]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto rs=[&]{string s;int l=2+rng()%(ml-1);while(l--)s+='a'+rng()%al;return s;};long v2=0;int b2=-1e9,b2m=-1e9;long runs=0,single=0,withA=0,multi=0,vA=0,vB=0,vC=0,vT=0,vJ=0;int bestT=-1e9,bestM=-1e9;string bm;
 auto eval=[&](VS&v)->double{n=v.size();cur_=v;L=0;for(auto&s:v)L+=s.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)o[i][j]=ov(v[i],v[j]);int O=L-optOv();double best=-1e6;
   for(int t=0;t<12;t++){Res r=run(0);runs++;int jm=2*r.G-2*r.W-r.OM-O;if(jm>-2)vJ++;if(2*r.G-2*r.W-r.OB2-O>0)v2++;b2=max(b2,2*r.G-2*r.W-r.OB2-O);if(r.maxm>1)b2m=max(b2m,2*r.G-2*r.W-r.OB2-O);
     if(r.maxm==1){single++;if(r.A)withA++;vA+=r.viol&1;vB+=(r.viol>>1)&1;vC+=(r.viol>>2)&1;int th=2*r.G-2*r.W-r.OB-O;if(th>0)vT++;bestT=max(bestT,th);if(mode==0&&r.A)best=max(best,(double)th);}
     else{multi++;if(jm>bestM){bestM=jm;bm="";for(auto&s:v)bm+=" "+s;bm+=" G="+to_string(r.G)+" W="+to_string(r.W)+" OM="+to_string(r.OM)+" OPT="+to_string(O);}if(mode==1)best=max(best,(double)jm);if(mode==2)best=max(best,(double)jm/O);}}
   return best;};
 while(el()<secs){VS v;do{v.clear();int k=4+rng()%(mn-3);while(k--)v.push_back(rs());}while(!okset(v));double cur=eval(v);
  for(int it=0;it<3000&&el()<secs;it++){double Tm=(mode==2?0.1:1.2)*(1-it/3000.)+1e-6;VS y=v;int z=rng()%6;int i=rng()%y.size();string&s=y[i];
   if(z==0&&(int)y.size()<mn)y.push_back(rs());else if(z==1&&y.size()>3)y.erase(y.begin()+i);else if(z==2)s[rng()%s.size()]='a'+rng()%al;else if(z==3&&(int)s.size()<ml){if(rng()%2)s+='a'+rng()%al;else s=string(1,'a'+rng()%al)+s;}else if(z==4&&s.size()>2){if(rng()%2)s.pop_back();else s.erase(0,1);}else s=rs();
   if(!okset(y))continue;double q=eval(y);if(q>=cur||exp((q-cur)/Tm)*4294967295.>rng()){cur=q;v=y;}}}
 printf("Thm2 violations %ld, max excess %d, on multi runs %d | ",v2,b2,b2m);printf("runs %ld single %ld (with absorbed cycle %ld) multi %ld | claim A/B/C violations %ld %ld %ld | Thm1 violations %ld (max excess %d) | JM(coupled,slack 2) violations %ld | best JM excess on multi runs %d :%s\n",runs,single,withA,multi,vA,vB,vC,vT,bestT,vJ,bestM,bm.c_str());}
