// Search dense blocks: connector U = hub+b (length d+1) plus short cycles (period p<d, containing b)
// hosted at vertices of the block graph.  Score = 2 - D/n, D = 1 - sum(d-p) + Ov (per block).
// Every reported Ov comes from an actual legal greedy run on r blocks of base vertices.
#include <bits/stdc++.h>
using namespace std;
typedef string S; static const char B='B';
mt19937 rng(1);
int d,k;
S rot(const S&w,int t){return w.substr(t)+w.substr(0,t);}
S per(const S&w,int start,int len){S o;for(int i=0;i<len;i++)o+=w[(start+i)%w.size()];return o;}
S canon(const S&w){S b=w;for(size_t t=1;t<w.size();t++)b=min(b,rot(w,t));return b;}
bool prim(const S&w){for(size_t t=1;t<w.size();t++)if(rot(w,t)==w)return false;return true;}
vector<S> verts(const S&w){vector<S>v;for(size_t t=0;t<w.size();t++)v.push_back(per(w,t,d));return v;}
vector<S> edges(const S&w){vector<S>v;for(size_t t=0;t<w.size();t++)v.push_back(per(w,t,k));return v;}
int ovb(const S&a,const S&b,bool same){ for(int l=d-1;l>0;l--){bool ok=true;for(int q=0;q<l&&ok;q++){char x=a[d-l+q],y=b[q]; if(x!=y||(x==B&&!same))ok=false;} if(ok)return l;} return 0;}
// greedy on r blocks of bases; returns total overlap of a run with random tie-breaks
struct Inst{int w;vector<vector<int>>same,diff;};
int runG(const Inst&I,int r,vector<array<int,3>>&ed){
  int N=I.w*r; vector<int>out(N,1),in(N,1),comp(N);iota(comp.begin(),comp.end(),0);
  function<int(int)>f=[&](int x){while(comp[x]!=x)x=comp[x]=comp[comp[x]];return x;};
  shuffle(ed.begin(),ed.end(),rng);
  // random priority per (type pair) to get structured runs half of the time
  if(rng()&1){vector<int>pr(I.w*I.w*2);for(auto&x:pr)x=rng()%1000;
    stable_sort(ed.begin(),ed.end(),[&](const array<int,3>&x,const array<int,3>&y){auto p=[&](const array<int,3>&e){return pr[((e[1]%I.w)*I.w+e[2]%I.w)*2+(e[1]/I.w==e[2]/I.w)];};return p(x)>p(y);});}
  stable_sort(ed.begin(),ed.end(),[](const array<int,3>&x,const array<int,3>&y){return x[0]>y[0];});
  int tot=0;for(auto&e:ed){int a=e[1],b=e[2];if(out[a]&&in[b]&&f(a)!=f(b)){out[a]=in[b]=0;comp[f(a)]=f(b);tot+=e[0];}}
  return tot;}
double evalB(const vector<S>&bs,int r,int tries){
  Inst I;I.w=bs.size();I.same.assign(I.w,vector<int>(I.w));I.diff=I.same;
  for(int i=0;i<I.w;i++)for(int j=0;j<I.w;j++){I.same[i][j]=i==j?0:ovb(bs[i],bs[j],true);I.diff[i][j]=ovb(bs[i],bs[j],false);}
  vector<array<int,3>>ed;
  for(int a=0;a<I.w*r;a++)for(int b=0;b<I.w*r;b++)if(a!=b){int o=(a/I.w==b/I.w)?I.same[a%I.w][b%I.w]:I.diff[a%I.w][b%I.w];if(o>0)ed.push_back({o,a,b});}
  int best=1e9;for(int t=0;t<tries;t++)best=min(best,runG(I,r,ed));
  // inter-block chains: r blocks have r-1 links; rescale conservatively
  return best/(double)r;}
int main(int c,char**v){
  k=atoi(v[1]);d=k-1;int A=atoi(v[2]);int maxm=atoi(v[3]);double secs=atof(v[4]);int minm=c>5?atoi(v[5]):1;if(c>6)rng.seed(atoi(v[6]));
  auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
  double best=-9;map<int,double>bm;long cnt=0;
  long total=1;for(int i=0;i<d;i++)total*=A;
  while(el()<secs){
    S h(d,'a'); // random hub: half the time structured (bordered)
    for(auto&x:h)x='a'+rng()%A;
    if(rng()%4){int p=d/2-1+rng()%4;if(p<1)p=1;if(p<d)for(int i=p;i<d;i++)if(rng()%10)h[i]=h[i-p];}
    S U=h+B; vector<S>cand;set<S>seen;vector<S>front=verts(U);
    for(int dep=0;dep<2;dep++){vector<S>nx;for(auto&x:front){if(x.find(B)==S::npos)continue;for(int p=2;p<d;p++){bool ok=true;for(int i=p;i<d&&ok;i++)ok=x[i]==x[i-p];if(!ok)continue;S w=x.substr(0,p);if(w.find(B)==S::npos||!prim(w))continue;S cc=canon(w);if(seen.insert(cc).second){cand.push_back(cc);for(auto&y:verts(cc))nx.push_back(y);}}}front=nx;}
    if(cand.empty())continue;
    for(int rep=0;rep<6;rep++){
      vector<S>ch=cand;shuffle(ch.begin(),ch.end(),rng);
      int m=minm+rng()%(maxm-minm+1);vector<S>cy={U};set<S>es;for(auto&e:edges(U))es.insert(e);set<S>vs;for(auto&x:verts(U))vs.insert(x);
      bool ch2=true;while(ch2&&(int)cy.size()-1<m){ch2=false;for(auto&w:ch){if(find(cy.begin(),cy.end(),w)!=cy.end())continue;auto E=edges(w);bool ok=true;for(auto&e:E)if(es.count(e)){ok=false;break;}if(!ok)continue;bool con=false;for(auto&x:verts(w))if(vs.count(x)){con=true;break;}if(!con)continue;cy.push_back(w);for(auto&e:E)es.insert(e);for(auto&x:verts(w))vs.insert(x);ch2=true;break;}}
      int mm=cy.size()-1;if(mm<minm)continue;
      int n=es.size(),gain=-1;for(size_t i=1;i<cy.size();i++)gain+=d-(int)cy[i].size();
      if(2+double(gain)/n<=max(best,bm.count(mm)?bm[mm]:-9.0))continue;
      // coordinate descent over bases
      for(int st=0;st<3;st++){
        vector<int>ph;for(auto&w:cy)ph.push_back(rng()%w.size());
        auto mk=[&](const vector<int>&ph){vector<S>b;for(size_t i=0;i<cy.size();i++)b.push_back(per(cy[i],ph[i],d));return b;};
        auto score=[&](const vector<int>&ph,int r,int t){auto b=mk(ph);set<S>q(b.begin(),b.end());if(q.size()<b.size())return 1e9;for(auto&x:b)if(x.find(B)==S::npos)return 1e9;return evalB(b,r,t);};
        double cur=score(ph,2,6);bool imp=true;
        while(imp){imp=false;for(size_t i=0;i<cy.size();i++)for(size_t t=0;t<cy[i].size();t++){auto q=ph;q[i]=t;double s=score(q,2,6);cnt++;if(s<cur-1e-9){cur=s;ph=q;imp=true;}}}
        double sc=2+(gain-cur)/n; double ref=bm.count(mm)?bm[mm]:-9;
        if(sc>ref+1e-9){double a4=score(ph,3,200)*3,a8=score(ph,6,400)*6;double s3=max((a8-a4)/3,a8/6);double sc3=2+(gain-s3)/n;if(sc3>ref+1e-9){bm[mm]=sc3;best=max(best,sc3);
          printf("k=%d m=%d n=%d gain=%d Ov=%.2f score=%.5f hub=%s cyc:",k,mm,n,gain,s3,sc3,h.c_str());for(size_t i=0;i<cy.size();i++)printf(" %s@%s",cy[i].c_str(),per(cy[i],ph[i],d).c_str());puts("");fflush(stdout);}}
      }
    }
  }
  printf("done k=%d evals=%ld\n",k,cnt);
}
