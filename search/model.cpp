// Integer model of star blocks with one private letter per cycle (generic letters elsewhere).
// cycle i: l_i+r_i=d-1 (shared vertex with U), period p_i>=max(l,r)+1, base beta_i, alpha_i=d-1-p_i-beta_i.
// Cycle index m = U: beta_U in[0,d-1], alpha_U=d-1-beta_U.  Same-block B-aligned overlap a_i+b_j+1 if contexts agree;
// common-letter "wrap" overlaps hold across blocks.
#include <bits/stdc++.h>
using namespace std; mt19937 rng(1);
int d; struct Cy{int l,r,p,b;};
int RR(int a,int b){return a+rng()%(b-a+1);}
struct M{vector<Cy>c;int u;};
int evalM(const M&m,int r,int tries){
  int w=m.c.size()+1,U=w-1;vector<array<int,2>>same(w*w,{0,0});auto al=[&](int i){return i==U?d-1-m.u:d-1-m.c[i].p-m.c[i].b;};auto be=[&](int i){return i==U?m.u:m.c[i].b;};
  auto aL=[&](int i,int j){if(i==U&&j==U)return d;if(i==U)return m.c[j].l;if(j==U)return m.c[i].l;return min(m.c[i].l,m.c[j].l);};
  auto aR=[&](int i,int j){if(i==U&&j==U)return d;if(i==U)return m.c[j].r;if(j==U)return m.c[i].r;return min(m.c[i].r,m.c[j].r);};
  vector<array<int,3>>ed;
  for(int i=0;i<w;i++)for(int j=0;j<w;j++){ if(i==j)continue;
    int wr=0; // i's suffix after last B (alpha_i letters) vs j's prefix before first B (beta_j letters)
    auto P=[&](int q){return q==U?d+1:m.c[q].p;};if(al(i)<=aR(i,j)){wr=max(wr,al(i)+be(j)-P(j)+1);}
    if(be(j)<=aL(i,j)){wr=max(wr,al(i)+be(j)-P(i)+1);}
    wr=max(wr,0); if(wr>min(al(i),be(j)))wr=min(al(i),be(j));
    int sm=wr; if(be(j)<=aL(i,j)&&al(i)<=aR(i,j))sm=max(sm,al(i)+be(j)+1);
    if(sm>=d)return 1e8;
    for(int x=0;x<r;x++)for(int y=0;y<r;y++){int o=x==y?sm:wr;if(o>0)ed.push_back({o,x*w+i,y*w+j});}}
  int best=1e9;vector<int>f(w*r),in(w*r),out(w*r);
  for(int t=0;t<tries;t++){shuffle(ed.begin(),ed.end(),rng);
    vector<int>pr(w*w*2);for(auto&x:pr)x=rng()%1000;
    auto key=[&](const array<int,3>&e){return pr[((e[1]%w)*w+e[2]%w)*2+(e[1]/w==e[2]/w)];};
    stable_sort(ed.begin(),ed.end(),[&](const array<int,3>&a,const array<int,3>&b){if(a[0]!=b[0])return a[0]>b[0];return key(a)>key(b);});
    iota(f.begin(),f.end(),0);fill(in.begin(),in.end(),0);fill(out.begin(),out.end(),0);
    function<int(int)>F=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};int tot=0;
    for(auto&e:ed)if(!out[e[1]]&&!in[e[2]]&&F(e[1])!=F(e[2])){out[e[1]]=in[e[2]]=1;f[F(e[1])]=F(e[2]);tot+=e[0];}
    best=min(best,tot);}
  return best;}
int main(int c,char**v){d=atoi(v[1]);int m=atoi(v[2]);double secs=atof(v[3]);rng.seed(atoi(v[4]));auto T0=chrono::steady_clock::now();
 auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};
 double gb=-9;
 auto fix=[&](Cy&x){x.l=max(1,min(d-2,x.l));x.r=d-1-x.l;int mn=max(x.l,x.r)+1;x.p=max(mn,min(d-1,x.p));int g=d-1-x.p;x.b=max(0,min(g,x.b));};
 auto sc=[&](const M&x,int r,int t){int n=d+1,g=-1;set<int>ls;for(auto&y:x.c){n+=y.p;g+=d-y.p;if(!ls.insert(y.l).second)return -9.0;}double ov=evalM(x,r,t)/(double)r;return 2+(g-ov)/n;};
 while(el()<secs){M x;x.c.resize(m);for(auto&y:x.c){y.l=RR(d/2-8,d/2+8);y.p=RR(0,d/2+10);y.b=(rng()%3==0)?0:(rng()%2?d:RR(0,d/2));fix(y);}x.u=RR(0,d-1);if(rng()%2)x.u=d/2+RR(-8,8);if(x.u<0)x.u=0;
  double cur=sc(x,2,4);int fail=0;
  while(fail<400&&el()<secs){M y=x;int k=1+rng()%2;while(k--){int q=rng()%(m+1);if(q==m)y.u=max(0,min(d-1,rng()%3?x.u+RR(-3,3):RR(0,d-1)));else{auto&z=y.c[q];int t=rng()%3;if(t==0)z.l+=RR(-3,3);else if(t==1)z.p+=RR(-3,3);else z.b=rng()%2?z.b+RR(-4,4):RR(0,d/2);fix(z);}}
   double s=sc(y,2,4);if(s>=cur){if(s>cur+1e-9)fail=0;cur=s;x=y;}fail++;}
  if(cur>gb-0.01){double s=sc(x,4,200);if(s>gb+1e-9){gb=s;printf("d=%d m=%d score=%.5f u=%d :",d,m,s,x.u);for(auto&y:x.c)printf(" (l=%d r=%d p=%d b=%d a=%d)",y.l,y.r,y.p,y.b,d-1-y.p-y.b);puts("");fflush(stdout);}}}
}
