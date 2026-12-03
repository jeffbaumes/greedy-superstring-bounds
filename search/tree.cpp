// Tree model: node 0 = connector through the hub (p=d+1). node i has parent, shared vertex (l,r), l+r=d-1, period p<=d+1, phase beta.
#include <bits/stdc++.h>
using namespace std; mt19937 rng(1);int d;
int RR(int a,int b){return a+rng()%(b-a+1);}
struct Nd{int par,l,p,b;};typedef vector<Nd> M;
bool ok(const M&m){for(size_t i=1;i<m.size();i++){auto&x=m[i];int r=d-1-x.l;if(x.par>=(int)i||x.par<0)return false;int mp=min(x.p,m[x.par].p);if(x.l<0||r<0||max(x.l,r)>mp-1||x.p>d+1)return false;if(x.p==m[x.par].p&&x.p<d+1)return false;if(x.b<0||x.b>=x.p)return false;
  if(x.par&&m[x.par].p+x.p<=d)return false;
  for(size_t j=1;j<i;j++)if(m[j].par==x.par&&m[j].l==x.l)return false;if(x.par&&m[x.par].l==x.l)return false;}
  return m[0].b>=0&&m[0].b<=d-1;}
int al(const Nd&x){int t=(d-1-x.b);return t<x.p?t:t%x.p;}
int evalM(const M&m,int r,int tries){int w=m.size();
  vector<vector<int>>L(w,vector<int>(w,d)),R=L;
  for(int i=0;i<w;i++)for(int j=0;j<w;j++)if(i!=j){int a=i,b=j,lo=d,ro=d;auto up=[&](int&x){lo=min(lo,m[x].l);ro=min(ro,d-1-m[x].l);x=m[x].par;};while(a!=b){if(a>b)up(a);else up(b);}L[i][j]=lo;R[i][j]=ro;}
  vector<array<int,3>>ed;
  for(int i=0;i<w;i++)for(int j=0;j<w;j++)if(i!=j){int A=al(m[i]),B=m[j].b,wr=0;
    if(A<=R[i][j])wr=max(wr,A+B-m[j].p+1);if(B<=L[i][j])wr=max(wr,A+B-m[i].p+1);wr=max(0,min(wr,min(A,B)));
    int sm=wr;if(B<=L[i][j]&&A<=R[i][j])sm=max(sm,A+B+1);if(sm>=d)return 1e8;
    for(int x=0;x<r;x++)for(int y=0;y<r;y++){int o=x==y?sm:wr;if(o>0)ed.push_back({o,x*w+i,y*w+j});}}
  // self wrap across blocks (i in block x -> i in block y): common-letter self overlap
  for(int i=0;i<w;i++){int wr=max(0,min(al(m[i])+m[i].b-m[i].p+1,min(al(m[i]),m[i].b)));if(wr)for(int x=0;x<r;x++)for(int y=0;y<r;y++)if(x!=y)ed.push_back({wr,x*w+i,y*w+i});}
  int best=1e9;vector<int>f(w*r),in(w*r),out(w*r);
  for(int t=0;t<tries;t++){shuffle(ed.begin(),ed.end(),rng);vector<int>pr(w*w*2);for(auto&x:pr)x=rng()%1000;
    auto key=[&](const array<int,3>&e){return pr[((e[1]%w)*w+e[2]%w)*2+(e[1]/w==e[2]/w)];};
    stable_sort(ed.begin(),ed.end(),[&](const array<int,3>&a,const array<int,3>&b){if(a[0]!=b[0])return a[0]>b[0];return key(a)>key(b);});
    iota(f.begin(),f.end(),0);fill(in.begin(),in.end(),0);fill(out.begin(),out.end(),0);
    auto F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};int tot=0;
    for(auto&e:ed)if(!out[e[1]]&&!in[e[2]]&&F(e[1])!=F(e[2])){out[e[1]]=in[e[2]]=1;f[F(e[1])]=F(e[2]);tot+=e[0];}best=min(best,tot);}
  return best;}
double sc(const M&x,int r,int t){if(!ok(x))return -9;int n=0,g=0;for(auto&y:x){n+=y.p;g+=d-y.p;}int ov=evalM(x,r,t);if(ov>1e7)return -9;return 2+(g-ov/(double)r)/n;}
int main(int c,char**v){d=atoi(v[1]);int m=atoi(v[2]);double secs=atof(v[3]);rng.seed(atoi(v[4]));auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};double gb=-9;
 while(el()<secs){M x(m+1);x[0]={-1,0,d+1,RR(0,d-1)};int tr=0;int str=c>5?atoi(v[5]):0;do{for(int i=1;i<=m;i++){x[i].par=rng()%2?0:rng()%i;if(str&&rng()%8)x[i].par=(i<=(m+1)/2)?0:i-(m+1)/2;x[i].l=d/2+RR(-6,6);int mn=max(x[i].l,d-1-x[i].l)+1;x[i].p=rng()%6?min(d,mn+RR(0,3)):d+1;x[i].b=RR(0,x[i].p-1);}}while(!ok(x)&&++tr<3000);if(!ok(x))continue;
  double cur=sc(x,2,4),T=0.02;int it=0,N=2500;
  for(;it<N&&el()<secs;it++){T=0.015*(1-it/(double)N);M y=x;int k=1+rng()%3;while(k--){int q=rng()%(m+1);auto&z=y[q];if(q==0)z.b=rng()%2?z.b+RR(-3,3):RR(0,d-1);else switch(rng()%5){case 0:z.l+=RR(-3,3);break;case 1:z.p+=RR(-2,2);break;case 2:z.b+=RR(-4,4);break;case 3:z.b=RR(0,z.p-1);break;default:if(rng()%4==0)z.par=rng()%q;else{z.l+=RR(-2,2);z.p=max(z.l,d-1-z.l)+1+RR(0,2);}}}
   double s=sc(y,2,4);if(s<0)continue;if(s>=cur||exp((s-cur)/T)*4294967295.0>rng()){cur=s;x=y;}}
  if(cur>gb-0.01){double a=sc(x,3,150);if(a<0)continue;double s=a;if(s>gb+1e-9){gb=s;printf("d=%d m=%d score=%.5f U:b=%d",d,m,s,x[0].b);for(int i=1;i<=m;i++)printf(" [%d<-%d l=%d p=%d b=%d a=%d]",i,x[i].par,x[i].l,x[i].p,x[i].b,al(x[i]));puts("");fflush(stdout);}}}}
