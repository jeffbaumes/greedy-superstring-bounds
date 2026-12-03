// Full-instance gap-word search, fast incremental version. Host tokens (letters):
//  A,C,E : common weight-1 gaps; B,D : private weight-1 gaps; x,y : common weight-0 (short) gaps; u,v : private weight-0 gaps;
//  digit after letter = weight (A2 = weight 2).
// Instance = windows of the periodic host => OPT <= |H|. Exact greedy with search-chosen tie priorities.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const ll P=1000000000000LL,E=100000; const int RB=4,MM=11,MN=MM*RB;
#include "core3.h"
struct Rng{uint64_t s;uint64_t operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s*0x2545F4914F6CDD1DULL;}}rg;
inline int R(int n){return (rg()>>33)%n;} inline int RR(int a,int b){return a+R(b-a+1);} inline double U(){return (rg()>>11)*(1.0/9007199254740992.0);}
struct Tok{int w,e,f,t;};
struct Str{int s,n;Tok L,R;};
struct G{ll L,R;int n;ll g[26];ll len;int f[26];int Lf,Rf;};
static inline ll val(const Tok&t,int i){return t.w*P+t.e*E+t.f*(ll)i;}
// gap filler types: token type t=0 common filler (id 0), t=2 second common filler (id 1), t=1 / t=3 filler private to the block (two groups)
static bool pl(ll L,int f,ll g,int gf){return L==0||(L<=g&&f==gf);}
static ll ovl(const G&a,const G&b){
  if(a.n<0&&b.n<0)return a.Lf!=b.Lf?0:(a.len==b.len?a.len-1:min(a.len,b.len));
  if(a.n<0)return a.Lf==b.Lf?min(a.len,b.L):0; if(b.n<0)return a.Rf==b.Lf?min(b.len,a.R):0;
  int k=a.n,l=b.n;for(int j=min(k,l);j>=0;j--){
   bool ok=true;for(int q=j-1;q>=0;q--)if(a.g[k-j+q]!=b.g[q]||a.f[k-j+q]!=b.f[q]){ok=false;break;}if(!ok)continue;
   if(j==k){if(!pl(b.L,b.Lf,a.L,a.Lf))continue;}else if(!pl(b.L,b.Lf,a.g[k-j-1]-1,a.f[k-j-1]))continue;
   if(j==l){if(!pl(a.R,a.Rf,b.R,b.Rf))continue;}else if(!pl(a.R,a.Rf,b.g[j]-1,b.f[j]))continue;
   ll s=b.L+a.R+1;for(int q=0;q<j;q++)s+=b.g[q];return s;}
  return a.Rf==b.Lf?min(a.R,b.L):0;}
static bool sub(const G&t,const G&s){
  if(t.n<0){if(s.n<0)return false;if((s.Lf==t.Lf&&s.L>=t.len)||(s.Rf==t.Lf&&s.R>=t.len))return true;for(int q=0;q<s.n;q++)if(s.f[q]==t.Lf&&s.g[q]-1>=t.len)return true;return false;}
  if(s.n<0)return false;
  for(int o=0;o+t.n<=s.n;o++){bool ok=true;for(int q=0;q<t.n;q++)if(t.g[q]!=s.g[o+q]||t.f[q]!=s.f[o+q]){ok=false;break;}if(!ok)continue;
   if(o==0?!pl(t.L,t.Lf,s.L,s.Lf):!pl(t.L,t.Lf,s.g[o-1]-1,s.f[o-1]))continue; if(o+t.n==s.n?!pl(t.R,t.Rf,s.R,s.Rf):!pl(t.R,t.Rf,s.g[o+t.n]-1,s.f[o+t.n]))continue;return true;}return false;}
struct St{int na;Tok al[8];int T;int host[16];int m;Str S[MM];unsigned char pr[MM][MM][4];};
struct Cache{G g[MM][RB];ll ov[MN][MN];}; // index i*RB+b
static double W;static int FMAX=3;
static void mk(const St&x,int i,int b,G&g){int cf=0;auto hg=[&](int t)->ll{int bb=b+1;while(t<0){t+=x.T;bb--;}while(t>=x.T){t-=x.T;bb++;}const Tok&k=x.al[x.host[t]];cf=k.t==0?0:k.t==2?1:100*k.t+50+bb;return val(k,bb);};
  const Str&s=x.S[i];if(s.n<0){g.n=-1;g.L=g.R=0;ll v=hg(s.s);g.Lf=g.Rf=cf;if(cf<2){for(int a=0;a<x.na;a++)if((x.al[a].t==0?0:x.al[a].t==2?1:-1)==cf)for(int bb=0;bb<=RB+1;bb++)v=max(v,val(x.al[a],bb));}g.len=v;return;}
  g.n=s.n;g.len=1;for(int q=0;q<s.n;q++){g.g[q]=hg(s.s+q);g.f[q]=cf;g.len+=g.g[q];}
  g.L=max(0LL,min(val(s.L,b+1),hg(s.s-1)-1));g.Lf=cf;g.R=max(0LL,min(val(s.R,b+1),hg(s.s+s.n)-1));g.Rf=cf;g.len+=g.L+g.R;}
// a private filler must sit in a host gap that no string contains as a closed gap
static bool hostok(const St&x){for(int i=0;i<x.m;i++)if(x.S[i].n<0){int t=x.al[x.host[x.S[i].s]].t;if(t==0||t==2)continue;for(int j=0;j<x.m;j++)if(x.S[j].n>0)for(int q=0;q<x.S[j].n;q++)if((x.S[j].s+q)%x.T==x.S[i].s)return false;}return true;}
static bool upd(const St&x,Cache&c,int i){if(!hostok(x))return false; // recompute string i ; false if substring problem
  for(int b=0;b<RB;b++)mk(x,i,b,c.g[i][b]);
  for(int b=0;b<RB;b++){const G&a=c.g[i][b];for(int j=0;j<x.m;j++)for(int d=0;d<RB;d++){if(j==i&&b==d){continue;}const G&z=c.g[j][d];if(a.len<=z.len){if(sub(a,z))return false;}if(z.len<=a.len){if(sub(z,a))return false;}}}
  for(int b=0;b<RB;b++){const G&a=c.g[i][b];int p=i*RB+b;for(int j=0;j<x.m;j++)for(int d=0;d<RB;d++){int q=j*RB+d;if(p==q){c.ov[p][q]=-1;continue;}c.ov[p][q]=ovl(a,c.g[j][d]);c.ov[q][p]=ovl(c.g[j][d],a);}}
  return true;}
static bool full(const St&x,Cache&c){if(!hostok(x))return false;for(int i=0;i<x.m;i++)for(int b=0;b<RB;b++)mk(x,i,b,c.g[i][b]);
  int N=x.m*RB;for(int p=0;p<N;p++)for(int q=0;q<N;q++)if(p!=q){const G&a=c.g[p/RB][p%RB],&z=c.g[q/RB][q%RB];if(a.len<=z.len&&sub(a,z))return false;}
  for(int p=0;p<N;p++)for(int q=0;q<N;q++)c.ov[p][q]=p==q?-1:ovl(c.g[p/RB][p%RB],c.g[q/RB][q%RB]);return true;}
static inline int dcl(int d){return d==0?0:d==1?1:d==-1?2:3;}
static int HI;static ll LC;
static inline double leftover(const St&x,const Cache&c,int rr){HI=x.m*rr; // greedy on first rr blocks
  static int id[MN];int n=0;ll tot=0;for(int i=0;i<x.m;i++)for(int b=0;b<rr;b++){id[n++]=i*RB+b;tot+=c.g[i][b].len;}
  static int f[MN],lst[MN],fst[MN];bool in[MN]={0},out[MN]={0}; // path: fst of end, lst of start
  for(int a=0;a<n;a++){lst[id[a]]=id[a];fst[id[a]]=id[a];}
  static int bj[MN];static ll bv[MN];
  auto key=[&](int p,int q)->ll{ll o=c.ov[p][q];return (o<<8)|x.pr[p/RB][q/RB][dcl(q%RB-p%RB)];};
  auto row=[&](int p){ll b=((P/100)<<8);int j=-1;int fs=fst[p];for(int a=0;a<n;a++){int q=id[a];if(in[q]||q==fs)continue;ll k=key(p,q);if(k>b){b=k;j=q;}}bj[p]=j;bv[p]=j<0?-1:b;};
  for(int a=0;a<n;a++)row(id[a]);
  while(1){ll b=0;int p=-1;for(int a=0;a<n;a++){int z=id[a];if(!out[z]&&bv[z]>b){b=bv[z];p=z;}}
    if(p<0)break;int q=bj[p];if(in[q]||fst[p]==q){row(p);continue;}
    tot-=c.ov[p][q];if(c.ov[p][q]>LC)HI--;out[p]=true;in[q]=true;int s=fst[p],e=lst[q];lst[s]=e;fst[e]=s;
    // a row of e may now be wrong (bj[e]==s invalid is checked lazily; s newly forbidden only)
    // rows that skipped a candidate because of cycle: the old end p's forbidden start s no longer matters. e's former forbidden start q is taken. fine.
  }
  return (double)tot/P;}
static ll selfo(const G&a){if(a.n<0)return -1;int k=a.n;for(int j=k-1;j>=0;j--){bool ok=true;for(int q=j-1;q>=0;q--)if(a.g[k-j+q]!=a.g[q]||a.f[k-j+q]!=a.f[q]){ok=false;break;}if(!ok)continue;
   if(!pl(a.L,a.Lf,a.g[k-j-1]-1,a.f[k-j-1]))continue;if(!pl(a.R,a.Rf,a.g[j]-1,a.f[j]))continue;ll s=a.L+a.R+1;for(int q=0;q<j;q++)s+=a.g[q];return s;}
  return a.Lf==a.Rf?min(a.R,a.L):0;}
static double MU=0.3,LF=0.5;static int KT=2;static double OPENW=1;static int MODE=0;struct Sc{double J,ratio,open,val,chg,K,pch,pex;};static double bK=-9;
static Sc evalS(const St&x,const Cache&c){KLC=(ll)(LF*W*P);Met r4,r2;static ll so[MN];for(int i=0;i<x.m;i++)for(int b=0;b<RB;b++)so[i*RB+b]=selfo(c.g[i][b]);
  static char pfb[MN];for(int i=0;i<x.m;i++)for(int b=0;b<RB;b++)pfb[i*RB+b]=x.S[i].n<0&&c.g[i][b].Lf>=100;PF=pfb;for(int z=0;z<2;z++){int rr=z?4:2;static int id[MN];int n=0;for(int i=0;i<x.m;i++)for(int b=0;b<rr;b++)id[n++]=i*RB+b;
   Met m=metrics(id,n,[&](int p,int q){return c.ov[p][q];},[&](int p){return so[p];},[&](int p){return c.g[p/RB][p%RB].len;},[&](int p,int q){return (int)x.pr[p/RB][q/RB][dcl(q%RB-p%RB)];},P/100);if(z)r4=m;else r2=m;}
  double q=1.0/P;double g=min((r4.G-r2.G)/2.0,r4.G/4.0)*q,w=max((r4.W-r2.W)/2.0,r4.W/4.0)*q,o=max((r4.OM-r2.OM)/2.0,r4.OM/4.0)*q,op=min((r4.open-r2.open)/2.0,r4.open/4.0)*q,ch=min((r4.chg-r2.chg)/2.0,r4.chg/4.0)*q;
  Sc s;double sh=max((r4.sharp-r2.sharp)/2.0,r4.sharp/4.0)*q,cg=max((r4.charge-r2.charge)/2.0,r4.charge/4.0)*q;s.J=(2*g-sh-W)/W;s.K=(2*g-cg-W)/W;s.ratio=g/W;s.open=op/W;s.chg=ch/W;s.pch=min((r4.pch-r2.pch)/2.0,r4.pch/4.0)*q/W;s.pex=min((r4.pex-r2.pex)/2.0,r4.pex/4.0)*q/W;double kh=r4.hi/4.0,gd=min((r4.gd-r2.gd)/2.0,r4.gd/4.0)*q/W;if(MODE>=4){double z=MODE==5?s.pex:s.pch;s.val=z>0.01?1.5+s.J+(s.ratio-2)*0.5+0.3*MU*(min(kh,(double)KT)-1):0.25*max(-2.0,s.J)+min(gd,0.5)*0.3+0.3*min(s.chg,0.5);}else if(MODE>=2){if(s.open>0.01)s.val=1.5+(MODE==2?s.J:s.ratio-2)+0.3*MU*(min(kh,(double)KT)-1);else s.val=min(gd,0.5)+0.25*max(-2.0,s.J);}else s.val=(MODE==0?s.J:s.ratio)+OPENW*min(gd,0.5)+MU*(min(kh,(double)KT)-1);return s;}

static St bestOpen;void show(const St&x,double s,FILE*o);static long nopen=0,nev2=0,npc=0,npe=0;static double pJ=-9,pR=-9,eJ=-9,eR=-9;static St bestP;static double bJ=-9,bJo=-9,bRo=-9,bR=-9;
static double score(const St&x,const Cache&c,int r1=2,int r2=4){Sc s=evalS(x,c);nev2++;if(s.J>bJ)bJ=s.J;if(s.pch>1e-3){npc++;pR=max(pR,s.ratio);if(s.J>pJ){pJ=s.J;bestP=x;}}if(s.pex>1e-3){npe++;eR=max(eR,s.ratio);eJ=max(eJ,s.J);}if(s.K>bK)bK=s.K;if(s.ratio>bR)bR=s.ratio;if(s.open>1e-3){nopen++;bRo=max(bRo,s.ratio);if(s.J>bJo){bJo=s.J;bestOpen=x;}}return 4+s.val;}
// slow exact check at arbitrary r
static double slow(const St&x,int r,vector<pair<int,int>>*tr=nullptr,vector<ll>*tv=nullptr){int N=x.m*r;vector<G>g(N);for(int i=0;i<x.m;i++)for(int b=0;b<r;b++)mk(x,i,b,g[b*x.m+i]);
  for(int p=0;p<N;p++)for(int q=0;q<N;q++)if(p!=q&&g[p].len<=g[q].len&&sub(g[p],g[q]))return -1;
  struct Ed{ll o;int p,a,b;};vector<Ed>ed;ll tot=0;int m=x.m;for(int a=0;a<N;a++){tot+=g[a].len;for(int b=0;b<N;b++)if(a!=b){ll o=ovl(g[a],g[b]);if(o>0)ed.push_back({o,x.pr[a%m][b%m][dcl(b/m-a/m)],a,b});}}
  sort(ed.begin(),ed.end(),[](const Ed&p,const Ed&q){if(p.o!=q.o)return p.o>q.o;if(p.p!=q.p)return p.p>q.p;if(p.a%1000!=q.a%1000)return p.a<q.a;return p.b<q.b;});
  vector<int>f(N);iota(f.begin(),f.end(),0);vector<char>in(N),out(N);function<int(int)>F=[&](int z){while(f[z]!=z)z=f[z]=f[f[z]];return z;};
  for(auto&e:ed){if(out[e.a]||in[e.b])continue;int p=F(e.a),q=F(e.b);if(p==q)continue;f[p]=q;out[e.a]=in[e.b]=1;tot-=e.o;if(tr){tr->push_back({e.a,e.b});tv->push_back(e.o);}}
  return (double)tot/P;}
static double conf(const St&x){double a=slow(x,4),b=slow(x,10);if(a<0||b<0)return -9;return min((b-a)/6,b/10)/W;}
static string nm;static double SP=0.5;
void show(const St&x,double s,FILE*o){fprintf(o,"score=%.5f host=%s W=%g al=",s,nm.c_str(),W);for(int i=0;i<x.na;i++)fprintf(o,"(%d,%d,%d,%d)",x.al[i].w,x.al[i].e,x.al[i].f,x.al[i].t);fprintf(o,"\n");
  for(int i=0;i<x.m;i++){auto&s=x.S[i];if(s.n<0){fprintf(o,"   %d FILLER pos=%d\n",i,s.s);continue;}fprintf(o,"   %d [%d,%d,%d | ",i,s.L.w,s.L.e,s.L.f);for(int q=0;q<s.n;q++){int z=s.s+q;fprintf(o,"%c%s",'a'+x.host[((z%x.T)+x.T)%x.T],z>=x.T?"'":"");}fprintf(o," | %d,%d,%d] s=%d n=%d\n",s.R.w,s.R.e,s.R.f,s.s,s.n);}
  vector<pair<int,int>>tr;vector<ll>tv;slow(x,3,&tr,&tv);fprintf(o,"   merges:");for(size_t i=0;i<tr.size();i++)fprintf(o," %d.%d>%d.%d:%.3f",tr[i].first/x.m,tr[i].first%x.m,tr[i].second/x.m,tr[i].second%x.m,tv[i]/(double)P);fprintf(o,"\n");fflush(o);}
static void pad(Tok&t,int mw){switch(R(6)){case 0:if(R(3)==0)t={0,RR(0,14),0};else if(R(2))t={0,0,0};else t={9,0,0};break;case 1:case 2:t={RR(1,mw),RR(0,12),0};break;case 3:t={mw>1?RR(0,mw):1,max(0,min(14,t.e+RR(-2,2))),0};break;default:t.e=max(0,min(14,t.e+RR(-2,2)));t.w=min(t.w,9);}}
static void big(const St&x,FILE*f){for(int r:{2,3,4,5,6,8,10,12,16,20}){if(r*x.m>250)break;int N=x.m*r;vector<G>g(N);for(int i=0;i<x.m;i++)for(int b=0;b<r;b++)mk(x,i,b,g[b*x.m+i]);
  bool bad=false;for(int p=0;p<N;p++)for(int q=0;q<N;q++)if(p!=q&&g[p].len<=g[q].len&&sub(g[p],g[q]))bad=true;
  vector<vector<ll>>ov(N,vector<ll>(N));for(int p=0;p<N;p++)for(int q=0;q<N;q++)ov[p][q]=p==q?selfo(g[p]):ovl(g[p],g[q]);vector<int>id(N);iota(id.begin(),id.end(),0);
  Met m=metrics(id.data(),N,[&](int p,int q){return ov[p][q];},[&](int p){return ov[p][p];},[&](int p){return g[p].len;},[&](int p,int q){return (int)x.pr[p%x.m][q%x.m][dcl(q/x.m-p/x.m)];},P/100);
  double q=1.0/P;fprintf(f,"   r=%d sharp-excess=%.3f sub=%d G=%.3f W=%.3f OM=%.3f open=%.3f | 2G-2W-OM=%.3f vs r*W=%.1f  excess=%.3f\n",r,(2*m.G-m.sharp)*q-r*W,(int)bad,m.G*q,m.W*q,m.OM*q,m.open*q,(2*m.G-2*m.W-m.OM)*q,r*W,(2*m.G-2*m.W-m.OM)*q-r*W);}
  fprintf(f,"   pr");for(int i=0;i<x.m;i++)for(int j=0;j<x.m;j++)for(int d=0;d<4;d++)fprintf(f," %d",x.pr[i][j][d]);fprintf(f,"\n");}
int main(int argc,char**argv){ // secsPerHost seed its extraStrings outfile ; hosts from stdin
 double secs=atof(argv[1]);if(getenv("MODE"))MODE=atoi(getenv("MODE"));if(getenv("OPENW"))OPENW=atof(getenv("OPENW"));if(getenv("SP"))SP=atof(getenv("SP"));if(getenv("MU"))MU=atof(getenv("MU"));if(getenv("FMAX"))FMAX=atoi(getenv("FMAX"));if(getenv("KT"))KT=atoi(getenv("KT"));rg.s=88172645463325252ULL^(atoll(argv[2])*0x9E3779B97F4A7C15ULL);for(int i=0;i<20;i++)rg();int its=atoi(argv[3]);int ex=atoi(argv[4]);FILE*out=fopen(argv[5],"a");
 double T0=argc>7?atof(argv[7]):0.06;double thr=argc>6?atof(argv[6]):2.3999;
 string hs;while(cin>>hs){nm=hs;St b0;memset(&b0,0,sizeof b0);map<string,int>ix;W=0;int mw=1;
  for(size_t i=0;i<hs.size();i++){char ch=hs[i];int w=islower(ch)?0:1;string k(1,ch);if(i+1<hs.size()&&isdigit(hs[i+1])){w=hs[i+1]-48;k+=hs[i+1];i++;}mw=max(mw,w);if(!ix.count(k)){int q=ix.size();ix[k]=q;b0.al[q]={w,0,(ch=='B'||ch=='D'||ch=='u'||ch=='v'),(ch=='P')?1:(ch=='Q')?3:(ch=='Z')?2:0};b0.na=q+1;}b0.host[b0.T++]=ix[k];W+=w;}
  int T=b0.T;vector<St> sd;if(getenv("SEED")){ifstream f(getenv("SEED"));string l;St q=b0;bool on=false;vector<int> big;while(getline(f,l)){if(l.compare(0,6,"score=")==0){size_t h=l.find("host=")+5;string hh=l.substr(h,l.find(' ',h)-h);on=hh==hs;q=b0;q.m=0;size_t p=l.find("al=");int a=0;while((p=l.find('(',p))!=string::npos){int w=0,e=0,ff=0,t=0;sscanf(l.c_str()+p,"(%d,%d,%d,%d)",&w,&e,&ff,&t);q.al[a++]={w,e,ff,t};p++;}}
      else if(on&&l.find("FILLER")!=string::npos){int ps=0;sscanf(l.c_str()+l.find("pos=")+4,"%d",&ps);q.S[q.m++]={ps,-1,{0,0,0,0},{0,0,0,0}};}
      else if(on&&l.find('[')!=string::npos&&l.find("s=")!=string::npos){Str z;memset(&z,0,sizeof z);sscanf(l.c_str()+l.find('[')+1,"%d,%d,%d",&z.L.w,&z.L.e,&z.L.f);size_t p=l.find('|');p=l.find('|',p+1);sscanf(l.c_str()+p+1," %d,%d,%d] s=%d n=%d",&z.R.w,&z.R.e,&z.R.f,&z.s,&z.n);if(q.m<MM)q.S[q.m++]=z;else on=false;}
      else if(on&&l.find("merges:")!=string::npos){for(auto&a:q.pr)for(auto&b:a)for(auto&z:b)z=R(50);size_t p=l.find(':')+1;stringstream ss(l.substr(p));string t;while(ss>>t){int a,i,c_,j;if(sscanf(t.c_str(),"%d.%d>%d.%d",&a,&i,&c_,&j)==4&&i<MM&&j<MM)q.pr[i][j][dcl(c_-a)]=60+R(40);}sd.push_back(q);on=false;}}
     fprintf(stderr,"%s: %zu seeds\n",hs.c_str(),sd.size());}
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double gb=-9;St gx;int hits=0,runs=0;long ev=0;static Cache c,c2;double tb=0;map<int,int>hist;
  while(el()<secs){St x;int tr=0;double cur=-1;do{x=b0;for(int q=0;q<x.na;q++){x.al[q].e=RR(x.al[q].w?0:2,14);if(x.al[q].f&&R(2))x.al[q].f=-1;}x.m=RR(2,min(MM-2,T));int n=RR(1,T);for(int i=0;i<x.m;i++)x.S[i]={R(T),max(0,n-(R(5)==0)),{1,RR(0,9),0},{1,RR(0,9),0}};for(int q=0;q<x.na;q++)if(x.al[q].t&&R(2)==0)x.al[q].f=R(3)-1;{int nf=R(FMAX+1);for(int q=0;q<nf&&x.m<MM;q++){x.S[x.m]={R(T),-1,{0,0,0,0},{0,0,0,0}};x.m++;}}for(auto&a:x.pr)for(auto&b:a)for(auto&z:b)z=R(100);if(!sd.empty()&&U()<SP){x=sd[R(sd.size())];}if(full(x,c)){cur=score(x,c);}}while(cur<0&&++tr<200000);
   if(cur<0)break;double best=cur;St bx=x;runs++;int maxm=MM;
   its=(int)(10000*exp(U()*log(60.)));T0=0.02*exp(U()*log(6.));KT=U()<0.6?2:3+R(2);LF=(U()<0.5?0.5:0.25+0.3*U())*2/KT;if(U()<0.15)MU=0;else MU=0.15+0.3*U();ex=R(6);maxm=min(MM,T+ex);for(int it=0;it<its;it++){if((it&255)==0&&el()>secs)break;double Tm=T0*(1-it/(double)its)+1e-5;St y=x;int k=1+R(3);bool all=false;unsigned ch=0;bool skip=false;
    while(k--){int m=y.m;switch(R(18)){case 17:{auto&t=y.al[R(y.na)];t.t=R(3)?R(2):R(4);if(t.t&&t.f)t.f=R(3)?0:t.f;all=true;break;}
     case 15:case 16:{int i=R(m);if(m>=maxm||y.S[i].n<0)break;Str s=y.S[i];int d=RR(1,4)*(R(2)?1:-1);if(s.L.w>8)s.L={1,RR(0,9),0};if(s.R.w>8)s.R={1,RR(0,9),0};s.L.e+=d;s.R.e-=d;y.S[m]=s;y.m++;for(int a=0;a<y.m;a++)for(int dd=0;dd<4;dd++){y.pr[a][m][dd]=R(100);y.pr[m][a][dd]=R(100);}all=true;break;}
     case 0:{auto&t=y.al[R(y.na)];int lo=t.w?0:2;t.e=R(2)?RR(lo,14):max(lo,min(16,t.e+RR(-2,2)));if(t.f&&R(3)==0)t.f=-t.f;all=true;break;}
     case 1:case 2:{int i=R(m);auto&s=y.S[i];s.s=(s.s+(R(2)?1:T-1))%T;ch|=1<<i;break;}
     case 3:case 4:{int i=R(m);auto&s=y.S[i];if(s.n<0)break;if(R(2)){if(s.n<24&&s.n<2*T){s.n++;if(R(2))s.s=(s.s+T-1)%T;}}else if(s.n){s.n--;if(R(2))s.s=(s.s+1)%T;}ch|=1<<i;break;}
     case 5:case 6:case 7:{int i=R(m);auto&s=y.S[i];if(s.n<0)break;pad(R(2)?s.L:s.R,mw);ch|=1<<i;break;}
     case 8:{if(m>=maxm)break;Str s=y.S[R(m)];if(R(4)==0||s.n<0){int cf=0;for(int a=0;a<m;a++)cf+=y.S[a].n<0;if(cf>=FMAX)break;if(s.n>=0)s={R(T),-1,{0,0,0,0},{0,0,0,0}};y.S[m]=s;y.m++;for(int a=0;a<y.m;a++)for(int d=0;d<4;d++){y.pr[a][m][d]=R(100);y.pr[m][a][d]=R(100);}all=true;break;}if(R(2))s.s=R(T);if(R(3)==0)s.n=RR(0,T+1);if(R(3)==0)pad(s.L,mw);if(R(3)==0)pad(s.R,mw);y.S[m]=s;y.m++;for(int a=0;a<y.m;a++)for(int d=0;d<4;d++){y.pr[a][m][d]=R(100);y.pr[m][a][d]=R(100);}all=true;break;}
     case 9:{if(m<=2)break;int d=R(m);for(int a=d;a<m-1;a++)y.S[a]=y.S[a+1];unsigned char np[MM][MM][4];memcpy(np,y.pr,sizeof np);for(int a=0,aa=0;a<m;a++){if(a==d)continue;for(int b=0,bb=0;b<m;b++){if(b==d)continue;memcpy(y.pr[aa][bb],np[a][b],4);bb++;}aa++;}y.m--;all=true;break;}
     case 10:case 11:case 12:y.pr[R(m)][R(m)][R(4)]=R(100);break;
     default:{int i=R(m);auto&s=y.S[i];auto&u=y.S[R(m)];if(s.n<0||u.n<0)break;if(R(2))s.L=u.L;else s.R=u.R;ch|=1<<i;}}}
    // evaluate
    ev++;bool ok=true;const Cache*pc=&c;
    if(all){ok=full(y,c2);pc=&c2;}
    else if(ch){memcpy(&c2,&c,sizeof c.g);for(int p=0;p<y.m*RB;p++)memcpy(c2.ov[p],c.ov[p],y.m*RB*sizeof(ll));for(int i=0;i<y.m&&ok;i++)if(ch>>i&1)for(int b=0;b<RB;b++)mk(y,i,b,c2.g[i][b]);for(int i=0;i<y.m&&ok;i++)if(ch>>i&1)ok=upd(y,c2,i);pc=&c2;}
    if(!ok)continue;double s=score(y,*pc);
    if(s>=cur||exp((s-cur)/Tm)>U()){cur=s;x=y;if(pc==&c2){memcpy(&c,&c2,sizeof c.g);for(int p=0;p<y.m*RB;p++)memcpy(c.ov[p],c2.ov[p],y.m*RB*sizeof(ll));}if(s>best+1e-7){best=s;bx=y;}}}
   static Cache c3;full(bx,c3);double s2=score(bx,c3);hist[(int)round(s2*1000)]++;if(s2>gb+1e-4){gb=s2;gx=bx;hits=0;tb=el();}if(fabs(s2-gb)<1e-4)hits++;}
  string h2;int kk=0;for(auto it=hist.rbegin();it!=hist.rend()&&kk<4;++it,++kk)h2+=" "+to_string(it->first)+"x"+to_string(it->second);
  {full(gx,c2);Sc z=evalS(gx,c2);printf("thm %.4f ",bK);bK=-9;printf("%.4f %s runs=%d hits=%d ev/s=%.0f | all: J %.4f ratio %.4f | open runs %ld: J %.4f ratio %.4f | state J %.4f ratio %.4f open %.3f chg %.3f conf %.4f\n",gb-4,hs.c_str(),runs,hits,ev/el(),bJ,bR,nopen,bJo,bRo,z.J,z.ratio,z.open,z.chg,conf(gx));fflush(stdout);if(getenv("DUMPO")&&bJo>-5){FILE*f=fopen(getenv("DUMPO"),"a");show(bestOpen,bJo,f);big(bestOpen,f);fclose(f);}printf("   private cut: %ld evals J %.4f ratio %.4f | private open: %ld evals J %.4f ratio %.4f\n",npc,pJ,pR,npe,eJ,eR);fflush(stdout);if(getenv("DUMPP")&&pJ>-5){FILE*f=fopen(getenv("DUMPP"),"a");show(bestP,pJ,f);big(bestP,f);fclose(f);}npc=npe=0;pJ=pR=eJ=eR=-9;nopen=0;bJ=bJo=bRo=bR=-9;}if(gb-4>thr)show(gx,gb-4,out);}
}
