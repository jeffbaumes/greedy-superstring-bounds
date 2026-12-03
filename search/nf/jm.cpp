// Attack (J*): 2G <= OPT + W + W_c + O_c on exact small instances, random-tie greedy runs + hill climbing.  also prints (I): G <= 2OPT + O_c - W_c
#include <bits/stdc++.h>
using namespace std; mt19937 rng; typedef vector<string> VS;
int ov(const string&a,const string&b){for(int l=min(a.size(),b.size())-1;l>0;l--)if(a.compare(a.size()-l,l,b,0,l)==0)return l;return 0;}
int n,o[14][14],L;
struct Res{int G,Wc,Oc,nc,ne;};
Res run(const vector<int>&pr){ // process edges by (overlap desc, priority)
  vector<array<int,4>>ed;for(int i=0;i<n;i++)for(int j=0;j<n;j++)ed.push_back({-o[i][j],pr[i*n+j],i,j});sort(ed.begin(),ed.end());
  vector<int>out(n,-1),in(n,-1),fst(n),lst(n),len(n),ev(n,0);for(int i=0;i<n;i++){fst[i]=lst[i]=i;}
  Res r{0,0,0,0,0};int tot=0;
  auto plen=[&](int s,int&cnt){int l=0;int x=s;cnt=0;while(1){cnt+=ev[x];if(out[x]<0)break;l+=-o[x][out[x]];x=out[x];}x=s;while(1){l+=len[x];if(out[x]<0)break;x=out[x];}return l;};
  (void)plen;extern VS cur_;for(int i=0;i<n;i++)len[i]=cur_[i].size();
  for(auto&e:ed){int a=e[2],b=e[3],ol=-e[0];if(out[a]>=0||in[b]>=0)continue;
    if(fst[a]==b){ // stuck event of path b..a
      int cnt,l=plen(b,cnt);if(cnt==0){r.nc++;r.Oc+=ol;r.Wc+=l-ol;}ev[b]++;continue;}
    out[a]=b;in[b]=a;tot+=ol;int s=fst[a],t=lst[b];lst[s]=t;fst[t]=s;}
  r.G=L-tot;return r;}
VS cur_;
int mgO(const vector<int>&pr){vector<array<int,4>>ed;for(int i=0;i<n;i++)for(int j=0;j<n;j++)ed.push_back({-o[i][j],pr[i*n+j],i,j});sort(ed.begin(),ed.end());
  vector<int>out(n,-1),in(n,-1),fst(n),lst(n);for(int i=0;i<n;i++)fst[i]=lst[i]=i;int O=0;
  for(auto&e:ed){int a=e[2],b=e[3];if(out[a]>=0||in[b]>=0)continue;out[a]=b;in[b]=a;if(fst[a]==b){O-=e[0];continue;}int s=fst[a],t=lst[b];lst[s]=t;fst[t]=s;}return O;}
int optOv(){static int d[1<<12][12];int F=1<<n;for(int m=0;m<F;m++)for(int i=0;i<n;i++)d[m][i]=-1;for(int i=0;i<n;i++)d[1<<i][i]=0;int r=0;for(int m=1;m<F;m++)for(int i=0;i<n;i++)if(d[m][i]>=0){if(m==F-1)r=max(r,d[m][i]);for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+o[i][j]);}return r;}
int cover(){static int d[1<<12];int F=1<<n;fill(d,d+F,-1);d[0]=0;for(int m=0;m<F;m++)if(d[m]>=0){int i=__builtin_popcount(m);if(i==n)continue;for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j]=max(d[m|1<<j],d[m]+o[i][j]);}return d[F-1];}
bool okset(VS&v){for(size_t i=0;i<v.size();i++)for(size_t j=0;j<v.size();j++)if(i!=j&&v[j].find(v[i])!=string::npos)return false;return true;}
struct Ev{double j;Res r;int O,W;double i1;};
Ev eval(VS&v,int tries,bool rel){n=v.size();cur_=v;L=0;for(auto&s:v)L+=s.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)o[i][j]=ov(v[i],v[j]);
  Ev b;b.j=-1e9;int MO=0;for(int t=0;t<30;t++){vector<int>pr(n*n);for(auto&x:pr)x=rng()%1000;MO=max(MO,mgO(pr));}int O=L-optOv(),W=L-cover();b.O=O;b.W=W;b.i1=-1e9;for(int t=0;t<tries;t++){vector<int>pr(n*n);for(auto&x:pr)x=rng()%1000;Res r=run(pr);double j=2*r.G-(O+2*W+MO);r.ne=MO;if(rel)j/=O;if(j>b.j){b.j=j;b.r=r;}b.i1=max(b.i1,(double)r.G-(2*O+r.Oc-r.Wc));}return b;}
int main(int c,char**a){double secs=atof(a[1]);rng.seed(atoi(a[2]));int mn=atoi(a[3]),ml=atoi(a[4]),al=atoi(a[5]);bool rel=atoi(a[6]);double gb=-1e9,gi=-1e9;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};long N=0;
 auto rs=[&]{string s;int l=2+rng()%(ml-1);while(l--)s+='a'+rng()%al;return s;};
 while(el()<secs){VS v;do{v.clear();int k=3+rng()%(mn-2);while(k--)v.push_back(rs());}while(!okset(v));
  Ev x=eval(v,12,rel);double cur=x.j,best=cur;VS bv=v;Ev be=x;
  for(int it=0;it<4000&&el()<secs;it++){double Tm=(rel?0.05:1.0)*(1-it/4000.)+1e-6;VS y=v;int z=rng()%6;int i=rng()%y.size();string&s=y[i];
   if(z==0&&(int)y.size()<mn)y.push_back(rs());else if(z==1&&y.size()>3)y.erase(y.begin()+i);else if(z==2)s[rng()%s.size()]='a'+rng()%al;else if(z==3&&(int)s.size()<ml){if(rng()%2)s+='a'+rng()%al;else s=string(1,'a'+rng()%al)+s;}else if(z==4&&s.size()>2){if(rng()%2)s.pop_back();else s.erase(0,1);}else s=rs();
   if(!okset(y))continue;Ev q=eval(y,12,rel);N++;gi=max(gi,q.i1);if(q.j>=cur||exp((q.j-cur)/Tm)*4294967295.>rng()){cur=q.j;v=y;if(q.j>best+1e-9){best=q.j;bv=y;be=q;}}}
  if(best>gb+1e-9){gb=best;printf("JMexcess %.4f G=%d OPT=%d W=%d Wc=%d Oc=%d nc=%d O_M=%d :",gb,be.r.G,be.O,be.W,be.r.Wc,be.r.Oc,be.r.nc,be.r.ne);for(auto&s:bv)printf(" %s",s.c_str());puts("");fflush(stdout);}}
 printf("evals %ld maxJ %.4f max(I) excess %.2f\n",N,gb,gi);}
