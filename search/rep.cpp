// Rep-level search. A block = set of cycles (token words, A common, B private, C common2, D private2), all gaps weight 1 at
// leading order. Stage 1 is assumed to close every cycle; piece i is a window of cycle_i^inf of leading length <= w_i + d_i,
// d_i = leading length of the longest common factor with its parent (max spanning tree; hub = same cycles of other blocks).
// Exact greedy on the pieces. Score = greedy(pieces)/W. This is an UPPER model: hits need a full instance afterwards.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937 rng(1); int RR(int a,int b){return a+rng()%(b-a+1);}
const ll P=1000000000000LL,E=100000; int SC=2;int WT[4]={1,1,1,1}; // pad granularity P/SC
struct G{ll L,R;int n;ll g[40];ll len;};
ll ovl(const G&a,const G&b){int k=a.n,l=b.n;for(int j=min(k,l);j>=0;j--){
   if(j==k){if(!(b.L<=a.L))continue;}else if(!(b.L<a.g[k-j-1]))continue;
   if(j==l){if(!(a.R<=b.R))continue;}else if(!(a.R<b.g[j]))continue;
   bool ok=true;for(int q=0;q<j&&ok;q++)ok=a.g[k-j+q]==b.g[q];if(!ok)continue;
   ll s=b.L+a.R+1;for(int q=0;q<j;q++)s+=b.g[q];return s;}
  return min(a.R,b.L);}
bool sub(const G&t,const G&s){for(int o=0;o+t.n<=s.n;o++){bool ok=true;for(int q=0;q<t.n&&ok;q++)ok=t.g[q]==s.g[o+q];if(!ok)continue;
   if(o==0?t.L>s.L:t.L>=s.g[o-1])continue; if(o+t.n==s.n?t.R>s.R:t.R>=s.g[o+t.n])continue;return true;}return false;}
// longest common factor (leading units) of two cyclic words; tokens as chars, same block or not
int lcf(const string&u,const string&v,bool same){int best=0;int a=u.size(),b=v.size();
  for(int i=0;i<a;i++)for(int j=0;j<b;j++){int n=0;while(n<2*(a+b)){char x=u[(i+n)%a],y=v[(j+n)%b];if(x!=y||(!same&&(x=='B'||x=='D')))break;n++;}
    if(n>=2*(a+b))continue;best=max(best,n+2);}return best;}
// exact longest common factor of two cyclic gap words
ll lcfx(const vector<ll>&u,const vector<ll>&v){ll best=0;int a=u.size(),b=v.size();
  for(int i=0;i<a;i++)for(int j=0;j<b;j++){ll pu=u[(i+a-1)%a],pv=v[(j+b-1)%b];if(pu==pv)continue;ll len=min(pu,pv)-1+1;int n=0;bool per=false;
    while(true){ll x=u[(i+n)%a],y=v[(j+n)%b];if(x!=y){len+=min(x,y)-1;break;}len+=x;if(++n>2*(a+b)){per=true;break;}}
    if(!per)best=max(best,len);}
  return best;}
struct Pc{int s,n;int aw,ae,bw,be;};
struct Cfg{vector<string>cy;vector<int>d;int W,O;};
bool mkCfg(Cfg&c){int m=c.cy.size();c.W=0;for(auto&w:c.cy)for(char ch:w)c.W+=WT[ch=='F'?1:ch=='H'?3:ch-'A'];vector<int>in(m,0);c.d.assign(m,0);c.O=0;vector<int>hub(m,0);
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)hub[i]=max(hub[i],lcf(c.cy[i],c.cy[j],false));
  vector<int>key=hub;for(int t=0;t<m;t++){int b=-1;for(int i=0;i<m;i++)if(!in[i]&&(b<0||key[i]>key[b]))b=i;in[b]=1;c.d[b]=key[b];c.O+=key[b];for(int i=0;i<m;i++)if(!in[i])key[i]=max(key[i],lcf(c.cy[b],c.cy[i],true));}
  return true;}
vector<ll> lastdx; vector<ll> lastH; map<vector<ll>,vector<ll>> HC;
struct St{vector<Pc>p;vector<int>te;int tf[4];vector<int>pr;int seed=0;};
ll tokv(const St&x,char c,int b){if(c=='F'){c='B';b++;}else if(c=='H'){c='D';b++;}int q=c-'A';return WT[q]*P+x.te[q]*E+(q%2?x.tf[q]*(ll)b:0);}
bool mkp(const Cfg&c,const St&x,int r,vector<G>&v){v.clear();int m=c.cy.size();if((x.te[0]==x.te[2]&&WT[0]==WT[2])||(abs(x.te[1]-x.te[3])<1&&WT[1]==WT[3])||(x.te[0]==x.te[1]&&WT[0]==WT[1])||(x.te[0]==x.te[3]&&WT[0]==WT[3])||(x.te[2]==x.te[1]&&WT[2]==WT[1])||(x.te[2]==x.te[3]&&WT[2]==WT[3]))return false;
  // links cached by (cycle set, tokens, r)
  struct Ca{vector<ll>wx,dx;};static map<vector<ll>,Ca>cache;static string cur;string id;for(auto&w:c.cy)id+=w+" ";if(id!=cur||cache.size()>200000){cache.clear();cur=id;}
  vector<ll>ky;ky.push_back(r);for(int q=0;q<4;q++){ky.push_back(x.te[q]);ky.push_back(q%2?x.tf[q]:0);}
  ky.push_back(x.seed);auto itc=cache.find(ky);if(itc==cache.end()){Ca ca;int N=m*(r+1);vector<vector<ll>>cw(N);for(int b=0;b<=r;b++)for(int i=0;i<m;i++)for(char q:c.cy[i])cw[(b+r)%(r+1)*m+i].push_back(tokv(x,q,b));
   // Build one global host H (gap list) by inserting cycles one at a time at their longest common factor with the current H.
   vector<ll>dx(N,0);vector<char>in(N,0);vector<int>ord(m);iota(ord.begin(),ord.end(),0);mt19937 rr(x.seed);shuffle(ord.begin(),ord.end(),rr);
   vector<ll>H;{int R0=r*m+ord[0];in[R0]=1;auto&w=cw[R0];for(int z=0;z<6;z++)for(ll q:w)H.push_back(q);}
   auto att=[&](const vector<ll>&u,int&bj,int&bq,int&bi){ll best=-1;int a=u.size(),n=H.size();vector<array<int,3>>tie;
     for(int i=0;i<a;i++)for(int j=0;j<=n;j++){ll pl=j?H[j-1]:0;ll pu=u[(i+a-1)%a];if(j&&pl==pu)continue;ll lp=j?min(pl,pu)-1:0;
       ll len=1+lp;int q=0;ll rp;while(true){if(j+q==n){rp=0;break;}if(H[j+q]!=u[(i+q)%a]){rp=min(H[j+q],u[(i+q)%a])-1;break;}len+=u[(i+q)%a];q++;}
       len+=rp;if(len>best){best=len;tie.clear();}if(len==best)tie.push_back({j,q,i});}
     auto t=x.seed%4==0?tie.front():x.seed%4==1?tie.back():x.seed%4==2?*min_element(tie.begin(),tie.end(),[](auto&p,auto&q){return p[2]!=q[2]?p[2]<q[2]:p[0]<q[0];}):*max_element(tie.begin(),tie.end(),[](auto&p,auto&q){return p[2]!=q[2]?p[2]<q[2]:p[0]>q[0];});bj=t[0];bq=t[1];bi=t[2];return best;};
   vector<int>od;for(int b=0;b<=r;b++)for(int z:ord)od.push_back((b+r)%(r+1)*m+z);
   for(int t=1;t<N;t++){ll bb=-1;int bk=-1,BJ=0,BQ=0,BI=0;
     for(int k:od)if(!in[k]){int j,q,i;ll v=att(cw[k],j,q,i);if(v>bb){bb=v;bk=k;BJ=j;BQ=q;BI=i;}}
     in[bk]=1;int a=cw[bk].size();vector<ll>nh(H.begin(),H.begin()+BJ);for(int y=0;y<BQ+a;y++)nh.push_back(cw[bk][(BI+y)%a]);nh.insert(nh.end(),H.begin()+BJ+BQ,H.end());H=nh;}
   // dx_i = largest l such that every window of length l+1 of cycle_i^inf is a factor of H
   {int n=H.size();for(int k=0;k<N;k++){auto&u=cw[k];int a=u.size();ll tot=0;for(ll q:u)tot+=q;
     auto okl=[&](ll len){ // all windows of length len
       for(int s0=0;s0<a;s0++){ll sum=1;ll pl=u[(s0+a-1)%a]-1;for(int q=0;q<60;q++){ // ones s0..s0+q
           ll K=len-sum;if(K<0)break;ll pr=u[(s0+q)%a]-1;ll lo=max(0LL,K-pr),hi=min(pl,K);
           if(lo<=hi){vector<pair<ll,ll>>iv;for(int j=0;j+q<=n;j++){bool g=true;for(int z=0;z<q&&g;z++)g=H[j+z]==u[(s0+z)%a];if(!g)continue;ll La=j?H[j-1]-1:0,Rb=j+q<n?H[j+q]-1:0;ll x0=max(lo,K-Rb),x1=min(hi,La);if(x0<=x1)iv.push_back({x0,x1});}
             sort(iv.begin(),iv.end());ll c0=lo;for(auto&p:iv){if(p.first>c0)break;c0=max(c0,p.second+1);}if(c0<=hi)return false;}
           sum+=u[(s0+q)%a];}}
       return true;};
     ll lo=0,hi=2*tot+6*P;while(lo<hi){ll mid=(lo+hi+1)/2;if(okl(mid+1))lo=mid;else hi=mid-1;}dx[k]=lo;}
    if(getenv("DBG")){fprintf(stderr,"H:");map<ll,string>nm;for(int b=0;b<=r;b++)for(int q=0;q<4;q++)nm[tokv(x,'A'+q,b)]=string(1,'A'+q)+(q%2?to_string(b):"");for(ll q:H)fprintf(stderr," %s",nm[q].c_str());fprintf(stderr,"\n");for(int k=0;k<m;k++)fprintf(stderr," blk1 %s dx=%.6f\n",c.cy[k].c_str(),dx[k]/(double)P);}}
   HC[ky]=H;ca.dx=dx;for(auto&w:cw){ll z=0;for(ll q:w)z+=q;ca.wx.push_back(z);}itc=cache.emplace(ky,ca).first;}
  const Ca&CA=itc->second;lastH=HC[ky];lastdx=CA.dx;
  for(int b=1;b<=r;b++)for(int i=0;i<m;i++){const string&w=c.cy[i];int T=w.size();const Pc&p=x.p[i];G g;g.n=p.n;g.len=1;
   for(int q=0;q<p.n;q++){g.g[q]=tokv(x,w[(p.s+q)%T],b);g.len+=g.g[q];}
   ll ol=tokv(x,w[(p.s+T-1)%T],b)-1,orr=tokv(x,w[(p.s+p.n)%T],b)-1;ll rl=max(0LL,p.aw*(P/SC)+p.ae*E),rr=max(0LL,p.bw*(P/SC)+p.be*E);
   ll tl=min(rl,ol),tr_=min(rr,orr);ll cl=ol,cr=orr;
   if(false)for(int z=0;z<m;z++){const string&u=c.cy[z];int U=u.size();for(int t=0;t<U;t++){
     bool A=u[t]==w[p.s%T]&&(p.n<2||u[(t+1)%U]==w[(p.s+1)%T]);if(A)cl=max(cl,tokv(x,u[(t+U-1)%U],b)-1);
     bool B=u[t]==w[(p.s+p.n-1)%T]&&(p.n<2||u[(t+U-1)%U]==w[(p.s+p.n-2)%T]);if(B)cr=max(cr,tokv(x,u[(t+1)%U],b)-1);}}
   g.len+=tl+tr_;if(g.len>CA.wx[(b-1)*m+i]+CA.dx[(b-1)*m+i])return false;g.len-=tl+tr_;g.L=min(rl,cl);g.R=min(rr,cr);g.len+=g.L+g.R;v.push_back(g);}return true;}
static inline int dcl(int d){return d==0?0:d==1?1:d==-1?2:3;}
bool one(const Cfg&c,St x,int i){Pc k=x.p[i];vector<G>v;for(auto&p:x.p)p={0,0,0,0,0,0};x.p[i]=k;for(int q=0;q<(int)x.p.size();q++)if(q!=i)x.p[q].n=0;return mkp(c,x,4,v);}
vector<pair<int,int>> trc;vector<ll> trv;
double sc(const Cfg&c,const St&x,int r1=2,int r2=4,bool tr=false){static vector<G>v;if(!mkp(c,x,r2,v))return -9;int N=v.size(),m=c.cy.size();
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b&&v[a].len<=v[b].len&&sub(v[a],v[b]))return -9;
  struct Ed{ll o;int p,a,b;};static vector<Ed>ed;ed.clear();for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b){ll o=ovl(v[a],v[b]);if(o>P/8)ed.push_back({o,x.pr[((a%m)*m+b%m)*4+dcl(b/m-a/m)],a,b});}
  sort(ed.begin(),ed.end(),[](const Ed&p,const Ed&q){if(p.o!=q.o)return p.o>q.o;if(p.p!=q.p)return p.p>q.p;return p.a!=q.a?p.a<q.a:p.b<q.b;});
  double res[2];int f[512];char in[512],out[512];if(tr){trc.clear();trv.clear();}
  for(int z=0;z<2;z++){int n=(z?r2:r1)*m;ll tot=0;for(int i=0;i<n;i++){f[i]=i;in[i]=out[i]=0;tot+=v[i].len;}auto F=[&](int q){while(f[q]!=q)q=f[q]=f[f[q]];return q;};
    for(auto&e:ed){if(e.a>=n||e.b>=n||out[e.a]||in[e.b])continue;int p=F(e.a),q=F(e.b);if(p==q)continue;f[p]=q;out[e.a]=in[e.b]=1;tot-=e.o;if(tr&&z){trc.push_back({e.a,e.b});trv.push_back(e.o);}}res[z]=(double)tot/P;}
  return min((res[1]-res[0])/(r2-r1),res[1]/r2)/c.W;}
int main(int argc,char**argv){double secs=atof(argv[1]);rng.seed(atoi(argv[2]));SC=atoi(argv[3]);int its=atoi(argv[4]);FILE*out=fopen(argv[5],"a");
 string line;while(getline(cin,line)){Cfg c;{stringstream ss(line);string w;for(int q=0;q<4;q++)WT[q]=1;while(ss>>w){if(w[0]=='w'){stringstream t(w.substr(2));string z;int q=0;while(getline(t,z,','))WT[q++]=stoi(z);}else c.cy.push_back(w);}}mkCfg(c);int m=c.cy.size();
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=-9;St gx;int hits=0,runs=0;
  double hceil=0;{vector<G>v;for(int q=0;q<(getenv("NS")?atoi(getenv("NS")):40);q++){St y;y.te={RR(0,12),RR(0,12),RR(0,12),RR(0,12)};for(int z=0;z<4;z++)y.tf[z]=rng()%2?1:-1;y.seed=rng()%16;y.p.assign(m,Pc{0,0,0,0,0,0});lastdx.clear();if(!mkp(c,y,4,v)&&lastdx.empty())continue;
    // average over middle blocks 2..3
    double o=0;for(int i=0;i<m;i++)o+=max({lastdx[i]+lastdx[m+i],lastdx[m+i]+lastdx[2*m+i],lastdx[2*m+i]+lastdx[3*m+i]})/2.0/P;hceil=max(hceil,1+o/c.W-(o-c.W)/(2.0*c.W));}}
  if(hceil<2.4+1e-3){printf("SKIP %s hceil=%.4f\n",line.c_str(),hceil);fflush(stdout);continue;}
  if(getenv("CEIL")){printf("KEEP %.4f %s\n",hceil,line.c_str());fflush(stdout);continue;}
  auto wtof=[&](char ch){return WT[ch=='F'?1:ch=='H'?3:ch-'A'];};
  St*cx=nullptr;
  auto rp=[&](int i,Pc&p){const string&w=c.cy[i];int T=w.size();int wl=0;for(char ch:w)wl+=wtof(ch);
    // leading target length = period + exact link rounded, from a probe of the link cache
    static vector<G>tv;St y=*cx;for(auto&q:y.p)q={0,0,0,0,0,0};mkp(c,y,4,tv);ll ld=lastdx[i];for(int b=1;b<4;b++)ld=min(ld,lastdx[b*(int)c.cy.size()+i]);int dq=(int)((ld+P/4)/(P/SC));int d=0;int tot=wl*SC+dq+d;
    p.s=rng()%T;p.aw=RR(0,wtof(w[(p.s+T-1)%T])*SC);int rem=tot-p.aw-(rng()%4==0);p.n=0;while(rem>=wtof(w[(p.s+p.n)%T])*SC&&p.n<36){rem-=wtof(w[(p.s+p.n)%T])*SC;p.n++;}p.bw=max(0,rem);
    if(rng()%2&&p.n>0&&p.bw==0){p.n--;p.bw=wtof(w[(p.s+p.n)%T])*SC;}p.ae=RR(-8,8);p.be=RR(-8,8);if(!p.aw&&p.ae<0)p.ae=0;if(!p.bw&&p.be<0)p.be=0;};
  while(el()<secs){St x;x.te={RR(0,12),RR(0,12),RR(0,12),RR(0,12)};for(int q=0;q<4;q++)x.tf[q]=rng()%2?1:-1;x.p.resize(m);cx=&x;x.seed=rng()%16;int tr=0;x.pr.resize(m*m*4);for(auto&z:x.pr)z=rng()%100;do{for(int i=0;i<m;i++){int q=0;do rp(i,x.p[i]);while(!one(c,x,i)&&++q<400);}}while(sc(c,x)<0&&++tr<300);double cur=sc(c,x);if(cur<0)continue;St bx=x;double best=cur;runs++;
   for(int it=0;it<its&&el()<secs;it++){double Tm=0.04*(1-it/(double)its)+1e-5;St y=x;cx=&y;int k=1+rng()%3;while(k--){int i=rng()%m;Pc&p=y.p[i];int T=c.cy[i].size();switch(rng()%9){
      case 0:rp(i,p);break;case 1:{if(rng()%10)break;int u=rng()%4;y.te[u]=RR(0,12);if(rng()%3==0)y.tf[u]=-y.tf[u];break;}
      case 2:p.ae=max(p.aw?-12:0,min(12,p.ae+RR(-3,3)));break;case 3:p.be=max(p.bw?-12:0,min(12,p.be+RR(-3,3)));break;
      case 4:y.pr[rng()%y.pr.size()]=rng()%100;break;
      case 5:{const string&w=c.cy[i];int dl=rng()%2?1:-1;p.aw+=dl;p.bw-=dl;if(p.aw>wtof(w[(p.s+T-1)%T])*SC){p.s=(p.s+T-1)%T;p.n++;p.aw=1;}else if(p.aw<0){p.aw=wtof(w[p.s%T])*SC-1;p.s=(p.s+1)%T;if(p.n)p.n--;}
        if(p.bw<0){if(p.n){p.n--;p.bw=wtof(w[(p.s+p.n)%T])*SC-1;}else p.bw=0;}else if(p.bw>wtof(w[(p.s+p.n)%T])*SC){p.n++;p.bw=1;}if(p.n>36)p.n=36;break;}
      case 6:if(rng()%2){p.aw=RR(0,wtof(c.cy[i][(p.s+T-1)%T])*SC);}else p.bw=RR(0,wtof(c.cy[i][(p.s+p.n)%T])*SC);break;
      case 7:{if(rng()%2)p.s=(p.s+(rng()%2?1:T-1))%T;else if(rng()%2)p.n=min(36,p.n+1);else if(p.n)p.n--;break;}
      default:y.pr[rng()%y.pr.size()]=rng()%100;}}
     double s=sc(c,y);if(s<0)continue;if(s>=cur||exp((s-cur)/Tm)*4294967295.0>rng()){cur=s;x=y;if(s>best+1e-7){best=s;bx=y;}}}
   double s2=sc(c,bx,3,9);if(s2>gb+1e-4){gb=s2;gx=bx;hits=0;}if(fabs(s2-gb)<1e-4)hits++;}
  if(gb<0){printf("FAIL %s hceil=%.4f\n",line.c_str(),hceil);fflush(stdout);continue;}
  printf("%.5f %s W=%d O=%d hceil=%.4f runs=%d hits=%d\n",gb,line.c_str(),c.W,[&]{vector<G>v;mkp(c,gx,4,v);ll q=0;if((int)lastdx.size()>=2*m)for(int i=0;i<m;i++)q+=lastdx[m+i];return c.O=(int)((q+P/4)/P);}(),hceil,runs,hits);
  if(getenv("DUMP")){FILE*f=fopen(getenv("DUMP"),"w");int R=8;vector<G>v;mkp(c,gx,R,v);fprintf(f,"H");for(ll q:lastH)fprintf(f," %lld",q);fprintf(f,"\n");for(size_t k=0;k<v.size();k++){fprintf(f,"R %d %d %lld %lld %lld",(int)(k/m)+1,(int)(k%m),v[k].L,v[k].R,lastdx[k]);for(int q=0;q<v[k].n;q++)fprintf(f," %lld",v[k].g[q]);fprintf(f,"\n");}
    for(int b=1;b<=R;b++)for(int i=0;i<m;i++){fprintf(f,"C %d %d",b,i);for(char q:c.cy[i])fprintf(f," %lld",tokv(gx,q,b));fprintf(f,"\n");}fclose(f);}
  if(gb>2.3999||getenv("SHOW")){for(int R:{4,6,9,12,16,20}){vector<G>v;bool k=mkp(c,gx,R,v);double q=k?sc(c,gx,1,R):-9;printf("   r=%d feasible=%d score(min slope,avg)=%.5f\n",R,(int)k,q);}
sc(c,gx,2,4,true);vector<G>v;mkp(c,gx,1,v);for(int i=0;i<m;i++){auto&p=gx.p[i];printf("   %s d=%d [%d/%d%+d|",c.cy[i].c_str(),c.d[i],p.aw,SC,p.ae);for(int q=0;q<p.n;q++)putchar(c.cy[i][(p.s+q)%c.cy[i].size()]);printf("|%d/%d%+d] len %.3f\n",p.bw,SC,p.be,v[i].len/(double)P);}
    printf("   tokens");for(int q=0;q<4;q++)printf(" %c:e%d f%d",'A'+q,gx.te[q],q%2?gx.tf[q]:0);printf("\n   merges");for(size_t i=0;i<trc.size();i++)printf(" %d.%d>%d.%d:%.3f",trc[i].first/m,trc[i].first%m,trc[i].second/m,trc[i].second%m,trv[i]/(double)P);puts("");}
  fflush(stdout);}
}
