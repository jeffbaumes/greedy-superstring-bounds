// Gap-word block search (general greedy). Real gap words, exact overlaps, exact greedy, free tie-breaking.
// Host H = B_1 B_2 ... B_r B_{r+1}; block = token list. Token value = w*P + e*E + f*i (f=0 common, f!=0 private).
// String = window of H: start token s (ones s..s+n), n gaps, pads L,R (w*P+e*E+f*i, clamped to the host gap-1).
// OPT <= |H| so score = greedy/|H| per block is a valid lower bound (checked again at large r by verify_gap.py).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
mt19937 rng(1); int RR(int a,int b){return a+rng()%(b-a+1);}
const ll P=1000000000000LL,E=100000;
struct Tok{int w,e,f;}; 
struct Str{int s,n;Tok L,R;};
struct St{vector<Tok> al;vector<int> host;vector<Str> S;vector<int> pr;}; // al: alphabet; pr: priorities [a*m+b]*3
static inline ll val(const Tok&t,int i){return t.w*P+t.e*E+t.f*(ll)i;}
struct G{ll L,R;int n;ll g[40];ll len;};
ll ovl(const G&a,const G&b){int k=a.n,l=b.n;for(int j=min(k,l);j>=0;j--){
   if(j==k){if(!(b.L<=a.L))continue;}else if(!(b.L<a.g[k-j-1]))continue;
   if(j==l){if(!(a.R<=b.R))continue;}else if(!(a.R<b.g[j]))continue;
   bool ok=true;for(int q=0;q<j&&ok;q++)ok=a.g[k-j+q]==b.g[q];if(!ok)continue;
   ll s=b.L+a.R+1;for(int q=0;q<j;q++)s+=b.g[q];return s;}
  return min(a.R,b.L);}
bool sub(const G&t,const G&s){ // t substring of s
  for(int o=0;o+t.n<=s.n;o++){bool ok=true;for(int q=0;q<t.n&&ok;q++)ok=t.g[q]==s.g[o+q];if(!ok)continue;
   if(o==0?t.L>s.L:t.L>=s.g[o-1])continue; if(o+t.n==s.n?t.R>s.R:t.R>=s.g[o+t.n])continue;return true;}return false;}
bool mk(const St&x,int r,vector<G>&v){int T=x.host.size(),m=x.S.size();v.clear();v.reserve(m*r);
  auto hg=[&](int b,int t)->ll{while(t<0){t+=T;b--;}while(t>=T){t-=T;b++;}return val(x.al[x.host[t]],b);};
  for(int b=1;b<=r;b++)for(auto&s:x.S){G g;g.n=s.n;g.len=1;for(int q=0;q<s.n;q++){g.g[q]=hg(b,s.s+q);g.len+=g.g[q];}
    g.L=max(0LL,min(val(s.L,b),hg(b,s.s-1)-1));g.R=max(0LL,min(val(s.R,b),hg(b,s.s+s.n)-1));g.len+=g.L+g.R;v.push_back(g);}
  return true;}
static inline int dcl(int d){return d==0?0:d==1?1:d==-1?2:3;}
double greedy(const St&x,int r,vector<pair<int,int>>*tr=nullptr,vector<ll>*tv=nullptr){vector<G>v;mk(x,r,v);int N=v.size(),m=x.S.size();
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b&&sub(v[a],v[b]))return -1;
  struct Ed{ll o;int p,a,b;};vector<Ed>ed;ed.reserve(N*N);ll tot=0;
  for(int a=0;a<N;a++){tot+=v[a].len;for(int b=0;b<N;b++)if(a!=b){ll o=ovl(v[a],v[b]);if(o>0)ed.push_back({o,x.pr[((a%m)*m+b%m)*4+dcl(b/m-a/m)],a,b});}}
  sort(ed.begin(),ed.end(),[](const Ed&p,const Ed&q){if(p.o!=q.o)return p.o>q.o;if(p.p!=q.p)return p.p>q.p;return make_pair(p.a,p.b)<make_pair(q.a,q.b);});
  vector<int>f(N),in(N),out(N);iota(f.begin(),f.end(),0);auto F=[&](int z){while(f[z]!=z)z=f[z]=f[f[z]];return z;};
  int c=N;for(auto&e:ed){if(c==1)break;if(out[e.a]||in[e.b])continue;int p=F(e.a),q=F(e.b);if(p==q)continue;f[p]=q;out[e.a]=in[e.b]=1;c--;tot-=e.o;if(tr){tr->push_back({e.a,e.b});tv->push_back(e.o);}}
  return (double)tot/P;}
double wT(const St&x){double s=0;for(int t:x.host)s+=x.al[t].w;return s;}
double sc(const St&x,int r1=2,int r2=4){static vector<G>v;mk(x,r2,v);int N=v.size(),m=x.S.size();
  for(int a=0;a<2*m&&a<N;a++)for(int b=0;b<2*m&&b<N;b++)if(a!=b&&v[a].len<=v[b].len&&sub(v[a],v[b]))return -9;
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b&&(a>=2*m||b>=2*m)&&v[a].len<=v[b].len&&sub(v[a],v[b]))return -9;
  struct Ed{ll o;int p,a,b;};static vector<Ed>ed;ed.clear();
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b){ll o=ovl(v[a],v[b]);if(o>P/2)ed.push_back({o,x.pr[((a%m)*m+b%m)*4+dcl(b/m-a/m)],a,b});}
  sort(ed.begin(),ed.end(),[](const Ed&p,const Ed&q){if(p.o!=q.o)return p.o>q.o;if(p.p!=q.p)return p.p>q.p;return p.a!=q.a?p.a<q.a:p.b<q.b;});
  double res[2];int f[512];char in[512],out[512];
  for(int z=0;z<2;z++){int n=(z?r2:r1)*m;ll tot=0;for(int i=0;i<n;i++){f[i]=i;in[i]=out[i]=0;tot+=v[i].len;}auto F=[&](int q){while(f[q]!=q)q=f[q]=f[f[q]];return q;};
    for(auto&e:ed){if(e.a>=n||e.b>=n||out[e.a]||in[e.b])continue;int p=F(e.a),q=F(e.b);if(p==q)continue;f[p]=q;out[e.a]=in[e.b]=1;tot-=e.o;}res[z]=(double)tot/P;}
  double T=wT(x);return min((res[1]-res[0])/(r2-r1),res[1]/r2)/T;}
void show(const St&x,double s){printf("score=%.5f T=%d m=%d host=",s,(int)x.host.size(),(int)x.S.size());for(int t:x.host)printf("%c",'A'+t);printf(" al=");for(auto&t:x.al)printf("(%d,%d,%d)",t.w,t.e,t.f);puts("");
  for(auto&s:x.S){printf("   [%d,%d,%d | ",s.L.w,s.L.e,s.L.f);for(int q=0;q<s.n;q++){int z=s.s+q;int T=x.host.size();int b=z>=T;printf("%c%s",'A'+x.host[z%T],b?"'":"");}printf(" | %d,%d,%d] s=%d n=%d\n",s.R.w,s.R.e,s.R.f,s.s,s.n);}
  vector<pair<int,int>>tr;vector<ll>tv;greedy(x,3,&tr,&tv);int m=x.S.size();printf("   merges:");for(size_t i=0;i<tr.size();i++)printf(" %d.%d>%d.%d:%.4f",tr[i].first/m,tr[i].first%m,tr[i].second/m,tr[i].second%m,(double)tv[i]/P);puts("");fflush(stdout);}
void dump(const St&x,FILE*f){fprintf(f,"%d",(int)x.al.size());for(auto&t:x.al)fprintf(f," %d %d %d",t.w,t.e,t.f);fprintf(f," %d",(int)x.host.size());for(int t:x.host)fprintf(f," %d",t);fprintf(f," %d",(int)x.S.size());for(auto&s:x.S)fprintf(f," %d %d %d %d %d %d %d %d",s.s,s.n,s.L.w,s.L.e,s.L.f,s.R.w,s.R.e,s.R.f);for(int p:x.pr)fprintf(f," %d",p);fprintf(f,"\n");fflush(f);}
St paper(){St x;x.al={{1,8,0},{1,1,1}}; // M, p
  x.host={0,0,1,0,1};
  x.S={{2,4,{1,2,0},{1,0,0}},{1,4,{1,0,0},{1,4,0}},{0,4,{1,0,0},{1,0,0}},{3,4,{1,0,0},{1,1,0}},{0,3,{1,1,0},{0,0,0}}};
  // X=pMpM needs tokens p M p M: host idx 2..5 ; Y=MpMp: 1..4 ; U=MMpM:0..3; V=MpMM:3..6 ; Z=MMp:0..2
  int m=5;x.pr.assign(m*m*4,0);auto pf=[&](int a,int b,int q){x.pr[(a*m+b)*4]=q;};pf(0,1,9);pf(2,3,9);pf(3,4,9);pf(1,2,9);return x;}
void mut(St&y,int maxT,int maxm,int maxw,int maxal){int m=y.S.size(),T=y.host.size();
  auto rtok=[&](Tok&t,bool pad){switch(rng()%5){case 0:t.e+=RR(-2,2);break;case 1:t.e=RR(-10,10);break;case 2:if(rng()%3==0)t.f=RR(-1,1);break;case 3:if(pad&&rng()%2)t.w=RR(0,maxw);break;default:t.e+=rng()%2?1:-1;}if(!pad&&t.w<1){t.w=0;if(t.e<1)t.e=RR(1,9);}t.e=max(-20,min(20,t.e));if(t.w==0&&t.e<0)t.e=0;};
  switch(rng()%16){
   case 0:y.host[rng()%T]=rng()%y.al.size();break;
   case 1:{if(T>=maxT)break;int p=rng()%(T+1);y.host.insert(y.host.begin()+p,rng()%y.al.size());if(rng()%2)for(auto&s:y.S){if(s.s>=p)s.s++;else if(s.s+s.n>p&&s.n<30&&rng()%2)s.n++;}for(auto&s:y.S)s.s%=(T+1);break;}
   case 2:{if(T<=2)break;int p=rng()%T;y.host.erase(y.host.begin()+p);for(auto&s:y.S){if(s.s>p)s.s--;else if(s.s+s.n>p&&s.n>0&&rng()%2)s.n--;}for(auto&s:y.S)s.s%=(T-1);break;}
   case 3:{auto&t=y.al[rng()%y.al.size()];bool c=t.f==0;rtok(t,false);if(c)t.f=0;else if(!t.f)t.f=1;if(maxw>1&&rng()%4==0)t.w=RR(0,maxw+1);if(t.w==0&&t.e<1)t.e=RR(1,9);break;}
   case 4:{auto&s=y.S[rng()%m];s.s=((s.s+RR(-1,1))%T+T)%T;break;}
   case 5:{auto&s=y.S[rng()%m];s.n=max(0,min(min(2*T,30),s.n+RR(-1,1)));break;}
   case 6:{auto&s=y.S[rng()%m];if(s.n>0){s.n--;if(rng()%2)s.s=(s.s+1)%T;else{}}break;}
   case 7:case 8:case 9:{auto&s=y.S[rng()%m];rtok(rng()%2?s.L:s.R,true);break;}
   case 10:{if(m>=maxm)break;Str s=y.S[rng()%m];if(rng()%2){s.s=rng()%T;s.n=RR(0,min(T+2,30));}
      y.S.push_back(s);vector<int>np((m+1)*(m+1)*4);for(auto&z:np)z=rng()%50;for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int q=0;q<4;q++)np[(a*(m+1)+b)*4+q]=y.pr[(a*m+b)*4+q];y.pr=np;break;}
   case 11:{if(m<=2)break;int d=rng()%m;vector<int>np;for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int q=0;q<4;q++)if(a!=d&&b!=d)np.push_back(y.pr[(a*m+b)*4+q]);y.S.erase(y.S.begin()+d);y.pr=np;break;}
   case 12:case 13:y.pr[rng()%y.pr.size()]=rng()%100;break;
   case 14:{auto&s=y.S[rng()%m];s.s=(s.s+T-1)%T;s.n=min(30,s.n+1);break;}
   default:{auto&s=y.S[rng()%m];auto&u=y.S[rng()%m];if(rng()%2)s.L=u.L;else s.R=u.R;}
  }}

void mutH(St&y,int maxm){int m=y.S.size(),T=y.host.size();
  auto pad=[&](Tok&t){switch(rng()%6){case 0:t=rng()%3==0?Tok{0,RR(0,14),0}:rng()%2?Tok{0,0,0}:Tok{1,99,0};break;case 1:case 2:t={1,RR(0,9),0};break;default:t.w=1;t.e=max(0,min(12,t.e+RR(-2,2)));}};
  switch(rng()%14){
   case 0:case 1:{auto&t=y.al[rng()%y.al.size()];int lo=t.w?0:2;t.e=rng()%2?RR(lo,12):max(lo,min(14,t.e+RR(-2,2)));if(t.f&&rng()%3==0)t.f=-t.f;break;}
   case 2:{auto&s=y.S[rng()%m];s.s=(s.s+(rng()%2?1:T-1))%T;break;}
   case 3:{auto&s=y.S[rng()%m];if(rng()%2){s.n=min(T+3,s.n+1);if(rng()%2)s.s=(s.s+T-1)%T;}else if(s.n){s.n--;if(rng()%2)s.s=(s.s+1)%T;}break;}
   case 4:case 5:case 6:{auto&s=y.S[rng()%m];pad(rng()%2?s.L:s.R);break;}
   case 7:{if(m>=maxm)break;Str s=y.S[rng()%m];if(rng()%2){s.s=rng()%T;}else s.s=(s.s+1)%T;if(rng()%3==0)s.n=RR(1,T+1);
      y.S.push_back(s);vector<int>np((m+1)*(m+1)*4);for(auto&z:np)z=rng()%100;for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int q=0;q<4;q++)np[(a*(m+1)+b)*4+q]=y.pr[(a*m+b)*4+q];y.pr=np;break;}
   case 8:{if(m<=2)break;int d=rng()%m;vector<int>np;for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int q=0;q<4;q++)if(a!=d&&b!=d)np.push_back(y.pr[(a*m+b)*4+q]);y.S.erase(y.S.begin()+d);y.pr=np;break;}
   case 9:case 10:case 11:y.pr[rng()%y.pr.size()]=rng()%100;break;
   default:{auto&s=y.S[rng()%m];auto&u=y.S[rng()%m];if(rng()%2)s.L=u.L;else s.R=u.R;}
  }}
// args: 2 secsPerHost seed maxExtra T0 its file host...
int main2(int c,char**v){double secs=atof(v[2]);rng.seed(atoi(v[3]));int ex=atoi(v[4]);double T0=atof(v[5]);int its=atoi(v[6]);FILE*out=fopen(v[7],"a");
 for(int h=8;h<c;h++){string hs=v[h];auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=-9;St gx;double tb=0;int runs=0,hit=0;int T=hs.size();int mx=0;for(char ch:hs)mx=max(mx,ch-'A');
  while(el()<secs){St x;int tr=0;do{x=St();for(int q=0;q<=mx;q++)x.al.push_back({q<4?1:0,RR(q<4?0:2,12),q%2?(rng()%2?1:-1):0});for(char ch:hs)x.host.push_back(ch-'A');int m=RR(2,T);int n=RR(1,T);for(int i=0;i<m;i++)x.S.push_back({(int)(rng()%T),max(0,n-(int)(rng()%6==0)),{1,RR(0,9),0},{1,RR(0,9),0}});x.pr.resize(m*m*4);for(auto&z:x.pr)z=rng()%100;}while(sc(x)<0&&++tr<100000);
   double cur=sc(x),best=cur;St bx=x;runs++;
   for(int it=0;it<its&&el()<secs;it++){double Tm=T0*(1-it/(double)its)+1e-5;St y=x;int k=1+rng()%3;while(k--)mutH(y,T+ex);double s=sc(y,2,4);if(s<0)continue;if(s>=cur||exp((s-cur)/Tm)*4294967295.0>rng()){cur=s;x=y;if(s>best+1e-7){best=s;bx=y;}}}
   double s2=sc(bx,3,9);if(s2>gb+1e-4){gb=s2;gx=bx;tb=el();hit=0;}if(fabs(s2-gb)<1e-4)hit++;}
  printf("%s best=%.5f at %.1fs runs=%d hits=%d\n",hs.c_str(),gb,tb,runs,hit);show(gx,gb);fprintf(out,"%.5f ",gb);dump(gx,out);}
 return 0;}
int main(int c,char**v){if(v[1][0]=='H')return main2(c,v);double secs=atof(v[1]);rng.seed(atoi(v[2]));int mode=atoi(v[3]);int maxT=atoi(v[4]),maxm=atoi(v[5]),maxw=atoi(v[6]),nal=atoi(v[7]),npr=atoi(v[8]);double T0=atof(v[9]);
  St pap=paper();double ps=sc(pap);if(mode==9){show(pap,ps);for(int r:{2,4,8,16})printf("r=%d %.4f\n",r,greedy(pap,r)/r);return 0;}
  FILE*out=fopen(v[10],"a");auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=-9;long ev=0;
  while(el()<secs){St x;
   if(mode==3){x=pap;for(auto&t:x.al)t.w*=maxw;for(auto&q:x.S){q.L.w*=maxw;q.R.w*=maxw;}for(int q=0;q<nal+npr;q++)x.al.push_back({RR(0,maxw),RR(2,9),q<nal?0:(rng()%2?1:-1)});}
   else if(mode==1){x=pap;while((int)x.al.size()<nal)x.al.push_back({1,RR(0,9),0});for(int q=0;q<npr;q++)x.al.push_back({1,RR(0,9),1});}
   else{do{x=St();for(int q=0;q<nal;q++)x.al.push_back({RR(1,maxw),RR(0,9),0});for(int q=0;q<npr;q++)x.al.push_back({RR(1,maxw),RR(0,9),1});int T=RR(3,maxT);for(int i=0;i<T;i++)x.host.push_back(rng()%x.al.size());int m=RR(3,min(maxm,T+2));for(int i=0;i<m;i++)x.S.push_back({(int)(rng()%T),RR(1,T),{1,RR(0,4),0},{1,RR(0,4),0}});x.pr.resize(m*m*4);for(auto&z:x.pr)z=rng()%100;}while(sc(x)<0);}
   double cur=sc(x),best=cur;St bx=x;int N=40000+rng()%100000;
   for(int it=0;it<N&&el()<secs;it++){double Tm=T0*(1-it/(double)N)+1e-5;St y=x;int k=1+rng()%3;while(k--)mut(y,maxT,maxm,maxw,y.al.size());double s=sc(y);ev++;if(s<0)continue;if(s>=cur||exp((s-cur)/Tm)*4294967295.0>rng()){cur=s;x=y;if(s>best+1e-9){best=s;bx=y;}}}
   // recheck at larger r
   double s2=sc(bx,3,9);if(s2>gb+1e-4){gb=s2;printf("[%.0fs ev=%ld] ",el(),ev);show(bx,s2);fprintf(out,"%.5f ",s2);dump(bx,out);}
  }printf("evals %ld best %.5f\n",ev,gb);}
