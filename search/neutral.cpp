// Anneal over sets of edge-disjoint cycles containing B (lengths 2..d+1), connected, including a connector through a B-free hub.
#include <bits/stdc++.h>
using namespace std;typedef string S;mt19937 rng(1);int d,k;S per(const S&w,int s,int n){S o;for(int i=0;i<n;i++)o+=w[(s+i)%w.size()];return o;}
int ovb(const S&a,const S&b,bool same){for(int l=d-1;l>0;l--){bool g=true;for(int q=0;q<l&&g;q++){char x=a[d-l+q],y=b[q];if(x!=y||((x=='B'||x=='C')&&!same))g=false;}if(g)return l;}return 0;}
int evalB(const vector<S>&bs,int r,int tries){int w=bs.size();vector<array<int,3>>ed;
  for(int i=0;i<w;i++)for(int j=0;j<w;j++){int sm=i==j?0:ovb(bs[i],bs[j],true),df=ovb(bs[i],bs[j],false);for(int x=0;x<r;x++)for(int y=0;y<r;y++){int o=x==y?sm:df;if(o>0)ed.push_back({o,x*w+i,y*w+j});}}
  int best=1e9;vector<int>f(w*r),in(w*r),out(w*r);for(int t=0;t<tries;t++){shuffle(ed.begin(),ed.end(),rng);vector<int>pr(w*w*2);for(auto&x:pr)x=rng()%1000;
    auto key=[&](const array<int,3>&e){return pr[((e[1]%w)*w+e[2]%w)*2+(e[1]/w==e[2]/w)];};stable_sort(ed.begin(),ed.end(),[&](const array<int,3>&a,const array<int,3>&b){if(a[0]!=b[0])return a[0]>b[0];return key(a)>key(b);});
    iota(f.begin(),f.end(),0);fill(in.begin(),in.end(),0);fill(out.begin(),out.end(),0);auto F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};int tot=0;for(auto&e:ed)if(!out[e[1]]&&!in[e[2]]&&F(e[1])!=F(e[2])){out[e[1]]=in[e[2]]=1;f[F(e[1])]=F(e[2]);tot+=e[0];}best=min(best,tot);}return best;}
int main(int c,char**v){k=atoi(v[1]);d=k-1;int A=atoi(v[2]);double secs=atof(v[3]);rng.seed(atoi(v[4]));double T00=c>5?atof(v[5]):0.03;int two=c>6?atoi(v[6]):0;auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 vector<S>cy;S al=two?"BC":"B";for(int i=0;i<A;i++)al+='a'+i;
 for(int p=2;p<=d+1;p++){long N=1;for(int i=0;i<p;i++)N*=al.size();for(long z=0;z<N;z++){S w;long q=z;for(int i=0;i<p;i++){w+=al[q%al.size()];q/=al.size();}if(w.find('B')==S::npos&&w.find('C')==S::npos)continue;bool mn=true;for(int t=1;t<p&&mn;t++)if(per(w,t,p)<=w)mn=false;if(mn)cy.push_back(w);}}
 int C=cy.size();vector<vector<S>>E(C),V(C);vector<vector<int>>byV;map<S,vector<int>>vc;for(int i=0;i<C;i++)for(size_t t=0;t<cy[i].size();t++){E[i].push_back(per(cy[i],t,k));V[i].push_back(per(cy[i],t,d));vc[V[i].back()].push_back(i);}
 auto hasHub=[&](int i,const S&h){for(auto&x:V[i])if(x==h)return true;return false;};
 double gb=-9;
 while(el()<secs){S hub;for(int i=0;i<d;i++)hub+='a'+rng()%A;map<int,int>st; // cycle->phase
  vector<int>cn;for(int i:vc[hub])if((int)cy[i].size()==d+1)cn.push_back(i);if(cn.empty())continue;int c0=cn[rng()%cn.size()];st[c0]=0;set<S>es(E[c0].begin(),E[c0].end());
  auto conn=[&](const map<int,int>&s){map<S,int>id;set<int>seen;vector<int>stk={c0};seen.insert(c0);while(stk.size()){int x=stk.back();stk.pop_back();for(auto&u:V[x])for(int y:vc[u])if(s.count(y)&&seen.insert(y).second)stk.push_back(y);}return seen.size()==s.size();};
  auto sc=[&](const map<int,int>&s,int r,int t){vector<S>bs;int n=0,g=0;set<S>q;for(auto&[i,ph]:s){S b=V[i][ph%V[i].size()];if((b.find('B')==S::npos&&b.find('C')==S::npos)||!q.insert(b).second)return -9.0;bs.push_back(b);n+=cy[i].size();g+=d-(int)cy[i].size();}int ov=evalB(bs,r,t);double D=ov/(double)r-g;return 2-D/n;};
  st[c0]=0;for(size_t t=0;t<V[c0].size();t++){st[c0]=t;if(sc(st,2,3)>0)break;}double cur=sc(st,2,4);if(cur<0)continue;
  int N=6000;for(int it=0;it<N&&el()<secs;it++){double T=T00*(1-it/(double)N)+1e-4;auto s2=st;auto es2=es;int mv=rng()%4;
   if(mv<2){auto itx=st.begin();advance(itx,rng()%st.size());auto&vv=V[itx->first];auto&L=vc[vv[rng()%vv.size()]];int y=L[rng()%L.size()];if(st.count(y))continue;bool okk=true;for(auto&e:E[y])if(es.count(e)){okk=false;break;}if(!okk)continue;
     // choose the best phase for y
     double bs=-9;int bp=0;for(size_t t=0;t<V[y].size();t++){s2[y]=t;double q=sc(s2,2,2);if(q>bs){bs=q;bp=t;}}if(bs<0)continue;s2[y]=bp;for(auto&e:E[y])es2.insert(e);}
   else if(mv==2){auto itx=st.begin();advance(itx,rng()%st.size());if(itx->first==c0)continue;int y=itx->first;s2.erase(y);if(!conn(s2))continue;for(auto&e:E[y])es2.erase(e);}
   else{auto itx=st.begin();advance(itx,rng()%st.size());s2[itx->first]=rng()%V[itx->first].size();}
   double q=sc(s2,2,4);if(q<0)continue;if(q>=cur||exp((q-cur)/T)*4294967295.0>rng()){cur=q;st=s2;es=es2;}}
  if(cur>gb-0.02){double a=sc(st,4,400);int n=0;for(auto&[i,p]:st)n+=cy[i].size();if(a>gb+1e-9){gb=a;printf("k=%d A=%d n=%d D=%.2f score=%.5f hub=%s:",k,A,n,(2-a)*n,a,hub.c_str());for(auto&[i,p]:st)printf(" %s@%s",cy[i].c_str(),V[i][p].c_str());puts("");fflush(stdout);}}}}
