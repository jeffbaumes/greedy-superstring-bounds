// Tree blocks realized by the most generic words: letters = union-find classes of forced equalities. Real overlaps only.
#include <bits/stdc++.h>
using namespace std; mt19937 rng(1);int d,k;int RR(int a,int b){return a+rng()%(b-a+1);}
struct Nd{int par,l,p,b;};typedef vector<Nd> M; typedef vector<int> W; // letter 0 = private b
bool ok(const M&m){for(size_t i=1;i<m.size();i++){auto&x=m[i];int r=d-1-x.l;if(x.par>=(int)i||x.par<0)return false;int mp=min(x.p,m[x.par].p);if(x.l<0||r<0||max(x.l,r)>mp-1||x.p>d+1)return false;if(x.b<0||x.b>=x.p)return false;}return m[0].b>=0&&m[0].b<=d-1;}
// words[i][o] = letter at offset o after b, o in [0,p)
bool build(const M&m,vector<W>&w){vector<int>off;int T=0;for(auto&x:m){off.push_back(T);T+=x.p;}vector<int>f(T);iota(f.begin(),f.end(),0);
  auto F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};for(size_t i=1;i<m.size();i++){int a=m[i].par,l=m[i].l,r=d-1-l;f[F(off[i])]=F(off[a]);for(int q=1;q<=r;q++)f[F(off[i]+q)]=F(off[a]+q);for(int q=1;q<=l;q++)f[F(off[i]+m[i].p-q)]=F(off[a]+m[a].p-q);}
  int b=F(0);map<int,int>id;id[b]=0;w.assign(m.size(),{});for(size_t i=0;i<m.size();i++)for(int o=0;o<m[i].p;o++){int c=F(off[i]+o);if(o&&c==b)return false;if(!id.count(c)){int z=id.size();id[c]=z;}w[i].push_back(id[c]);}return true;}
W per(const W&w,int s,int n){W o;int p=w.size();for(int i=0;i<n;i++)o.push_back(w[((s+i)%p+p)%p]);return o;}
bool dist(const vector<W>&w){set<W>es;for(auto&x:w)for(size_t t=0;t<x.size();t++)if(!es.insert(per(x,t,k)).second)return false;return true;}
int ovb(const W&a,const W&b,bool same){for(int l=d-1;l>0;l--){bool g=true;for(int q=0;q<l&&g;q++){int x=a[d-l+q],y=b[q];if(x!=y||(x==0&&!same))g=false;}if(g)return l;}return 0;}
int evalB(const vector<W>&bs,int r,int tries){int w=bs.size();vector<array<int,3>>ed;
  for(int i=0;i<w;i++)for(int j=0;j<w;j++){int sm=i==j?0:ovb(bs[i],bs[j],true),df=ovb(bs[i],bs[j],false);if(i!=j&&bs[i]==bs[j])return 1e8;for(int x=0;x<r;x++)for(int y=0;y<r;y++){int o=x==y?sm:df;if(o>0)ed.push_back({o,x*w+i,y*w+j});}}
  int best=1e9;vector<int>f(w*r),in(w*r),out(w*r);for(int t=0;t<tries;t++){shuffle(ed.begin(),ed.end(),rng);vector<int>pr(w*w*2);for(auto&x:pr)x=rng()%1000;
    auto key=[&](const array<int,3>&e){return pr[((e[1]%w)*w+e[2]%w)*2+(e[1]/w==e[2]/w)];};stable_sort(ed.begin(),ed.end(),[&](const array<int,3>&a,const array<int,3>&b){if(a[0]!=b[0])return a[0]>b[0];return key(a)>key(b);});
    iota(f.begin(),f.end(),0);fill(in.begin(),in.end(),0);fill(out.begin(),out.end(),0);auto F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};int tot=0;for(auto&e:ed)if(!out[e[1]]&&!in[e[2]]&&F(e[1])!=F(e[2])){out[e[1]]=in[e[2]]=1;f[F(e[1])]=F(e[2]);tot+=e[0];}best=min(best,tot);}return best;}
double sc(const M&x,int r,int t,bool slope=false){if(!ok(x))return -9;vector<W>w;if(!build(x,w)||!dist(w))return -9;vector<W>bs;int n=0,g=0;for(size_t i=0;i<x.size();i++){n+=x[i].p;g+=d-x[i].p;bs.push_back(per(w[i],-x[i].b,d));}
  // base b-count and b-free
  int ov=evalB(bs,r,t);if(ov>1e7)return -9;if(slope){int o2=evalB(bs,2*r,t);return 2+(g-max((o2-ov)/(double)r,o2/(2.0*r)))/n;}return 2+(g-ov/(double)r)/n;}
void pr(const M&x){vector<W>w;build(x,w);for(size_t i=0;i<x.size();i++){printf("   [%d<-%d l=%d p=%d b=%d] ",(int)i,x[i].par,x[i].l,x[i].p,x[i].b);for(int c:w[i])printf("%c",c==0?'B':c<27?'a'+c-1:'0'+c-27);puts("");}fflush(stdout);}
#ifndef NOMAIN
int main(int c,char**v){d=atoi(v[1]);k=d+1;int m=atoi(v[2]);double secs=atof(v[3]);rng.seed(atoi(v[4]));int str=c>5?atoi(v[5]):0;auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};double gb=-9;
 while(el()<secs){M x(m+1);int tr=0;do{x[0]={-1,0,d+1,RR(0,d-1)};for(int i=1;i<=m;i++){x[i].par=rng()%2?0:rng()%i;if(str&&rng()%8)x[i].par=(i<=(m+1)/2)?0:i-(m+1)/2;x[i].l=d/2+RR(-6,6);int mn=max(x[i].l,d-1-x[i].l)+1;x[i].p=min(d,mn+RR(0,3));x[i].b=RR(0,x[i].p-1);}}while(sc(x,1,1)<0&&++tr<20000);if(sc(x,1,1)<0)continue;
  double cur=sc(x,2,4),T;int N=1500;for(int it=0;it<N&&el()<secs;it++){T=0.015*(1-it/(double)N);M y=x;int q0=1+rng()%3;while(q0--){int q=rng()%(m+1);auto&z=y[q];if(q==0)z.b=rng()%2?z.b+RR(-3,3):RR(0,d-1);else switch(rng()%5){case 0:z.l+=RR(-3,3);break;case 1:z.p+=RR(-2,2);break;case 2:z.b+=RR(-4,4);break;case 3:z.b=RR(0,z.p-1);break;default:if(rng()%4==0)z.par=rng()%q;else{z.l+=RR(-2,2);z.p=max(z.l,d-1-z.l)+1+RR(0,2);}}}
   double s=sc(y,2,4);if(s<0)continue;if(s>=cur||exp((s-cur)/T)*4294967295.0>rng()){cur=s;x=y;}}
  if(cur>gb-0.01){double s=sc(x,3,200,true);if(s>gb+1e-9){gb=s;printf("k=%d m=%d score=%.5f\n",k,m,s);pr(x);}}}}
#endif
