// Hub-sharing letter blocks: host = cyclic word of T letters (a,b,c,d common; X,Y private per block). Strings = windows. OPT <= T per block + O(1).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
#include "core.h"
struct Rng{uint64_t s;uint64_t operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s*0x2545F4914F6CDD1DULL;}}rg;
inline int R(int n){return (rg()>>33)%n;}inline int RR(int a,int b){return a+R(b-a+1);}inline double U(){return (rg()>>11)*(1.0/9007199254740992.0);}
const int RB=4,MM=13,MN=MM*RB;int AL=3,NP=1,MXL=40;
struct St{int T;signed char h[40];int m;int s[MM],l[MM];unsigned char pr[MM][MM][4];};
static int dcl(int d){return d==0?0:d==1?1:d==-1?2:3;}
static vector<int> S[MN];static int O[MN][MN];
static bool build(const St&x,int RBB){for(int i=0;i<x.m;i++)for(int b=0;b<RBB;b++){auto&v=S[i*RB+b];v.resize(x.l[i]);for(int q=0;q<x.l[i];q++){int t=x.s[i]+q,bb=b+1;while(t>=x.T){t-=x.T;bb++;}int c=x.h[t];v[q]=c<10?c:(100+c*64+bb);}}
  int N=x.m*RB;for(int p=0;p<N;p++){if(p%RB>=RBB)continue;for(int q=0;q<N;q++){if(q%RB>=RBB)continue;auto&a=S[p],&b=S[q];int la=a.size(),lb=b.size();
     if(p!=q&&la<=lb){for(int o=0;o+la<=lb;o++)if(a[0]==b[o]&&equal(a.begin(),a.end(),b.begin()+o))return false;}
     int k=min(la,lb)-1;for(;k>0;k--)if(a[la-k]==b[0]&&equal(b.begin(),b.begin()+k,a.begin()+la-k))break;O[p][q]=k;}}
  return true;}
static double OPEN=1;static int MODE=0;struct Sc{double J,ratio,open,val;};
static Sc ev(const St&x){Met r4,r2;for(int z=0;z<2;z++){int rr=z?4:2;static int id[MN];int n=0;for(int i=0;i<x.m;i++)for(int b=0;b<rr;b++)id[n++]=i*RB+b;
   Met m=metrics(id,n,[&](int p,int q){return (ll)O[p][q];},[&](int p){return (ll)O[p][p];},[&](int p){return (ll)S[p].size();},[&](int p,int q){return (int)x.pr[p/RB][q/RB][dcl(q%RB-p%RB)];},0);if(z)r4=m;else r2=m;}
  double g=min((r4.G-r2.G)/2.0,r4.G/4.0),w=max((r4.W-r2.W)/2.0,r4.W/4.0),o=max((r4.OM-r2.OM)/2.0,r4.OM/4.0),op=min((r4.open-r2.open)/2.0,r4.open/4.0);
  Sc s;s.J=(2*g-2*w-o-x.T)/x.T;s.ratio=g/x.T;s.open=op/x.T;double cap=min(s.open,0.15);s.val=MODE==0?s.J+OPEN*cap:MODE==1?s.ratio+OPEN*cap:s.ratio;return s;}
int main(int c,char**v){double secs=atof(v[1]);rg.s=88172645463325252ULL^(atoll(v[2])*0x9E3779B97F4A7C15ULL);for(int i=0;i<20;i++)rg();MODE=atoi(v[3]);int Tmin=atoi(v[4]),Tmax=atoi(v[5]);AL=atoi(v[6]);NP=atoi(v[7]);OPEN=atof(v[8]);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=-9;long nev=0,nopen=0;double bJopen=-9,bRopen=-9,bJ=-9,bR=-9;St gx;Sc gs{};
 auto rl=[&]{return (signed char)(U()<0.15?10+R(NP):R(AL));};
 while(el()<secs){St x;Sc cur;int tr=0;while(1){x.T=RR(Tmin,Tmax);for(int i=0;i<x.T;i++)x.h[i]=rl();if(U()<0.5){ // periodic pieces
     int p=RR(1,4),st=R(x.T),ln=min(x.T,RR(p,4*p));for(int q=p;q<ln;q++)x.h[(st+q)%x.T]=x.h[(st+q-p)%x.T];}
   x.m=RR(3,7);int L=RR(3,x.T);for(int i=0;i<x.m;i++){x.s[i]=R(x.T);x.l[i]=max(2,L+RR(-2,2));}for(auto&a:x.pr)for(auto&b:a)for(auto&z:b)z=R(100);if(build(x,RB)){cur=ev(x);break;}if(++tr>20000)break;}
  if(tr>20000)break;double best=cur.val;int its=(int)(6000*exp(U()*log(10.))),na=0;double T0=0.03*exp(U()*log(6.));
  for(int it=0;it<its;it++){if((it&63)==0&&el()>secs)break;double Tm=T0*(1-it/(double)its)+1e-5;St y=x;int k=1+R(3);while(k--){int i=R(y.m);switch(R(13)){case 0:y.h[R(y.T)]=rl();break;
     case 1:if(y.T<Tmax){int p=R(y.T+1);for(int q=y.T;q>p;q--)y.h[q]=y.h[q-1];y.h[p]=p&&R(2)?y.h[p-1]:rl();y.T++;for(int j=0;j<y.m;j++){if(y.s[j]>=p)y.s[j]=(y.s[j]+1)%y.T;else if(y.s[j]+y.l[j]>p&&R(2))y.l[j]++;}}break;
     case 2:if(y.T>Tmin){int p=R(y.T);for(int q=p;q+1<y.T;q++)y.h[q]=y.h[q+1];y.T--;for(int j=0;j<y.m;j++){if(y.s[j]>p)y.s[j]--;else if(y.s[j]+y.l[j]>p&&y.l[j]>2&&R(2))y.l[j]--;y.s[j]%=y.T;}}break;
     case 3:y.s[i]=(y.s[i]+(R(2)?1:y.T-1))%y.T;break;case 4:case 5:if(R(2)){if(y.l[i]<MXL&&y.l[i]<2*y.T)y.l[i]++;}else if(y.l[i]>2)y.l[i]--;break;
     case 6:if(R(2)){if(y.l[i]<MXL){y.l[i]++;y.s[i]=(y.s[i]+y.T-1)%y.T;}}else if(y.l[i]>2){y.l[i]--;y.s[i]=(y.s[i]+1)%y.T;}break;
     case 7:if(y.m<MM){int j=y.m++;y.s[j]=(y.s[i]+RR(-2,2)+y.T)%y.T;y.l[j]=max(2,min(MXL,y.l[i]+RR(-2,2)));for(int a=0;a<y.m;a++)for(int d=0;d<4;d++){y.pr[a][j][d]=R(100);y.pr[j][a][d]=R(100);}}break;
     case 8:if(y.m>2){int j=--y.m;y.s[i]=y.s[j];y.l[i]=y.l[j];for(int a=0;a<y.m;a++)for(int d=0;d<4;d++){y.pr[i][a][d]=y.pr[j][a][d];y.pr[a][i][d]=y.pr[a][j][d];}}break;
     case 9:{int p=RR(1,5),st=R(y.T);y.h[(st+p)%y.T]=y.h[st];break;}
     default:y.pr[R(y.m)][R(y.m)][R(4)]=R(100);}}
   nev++;if(!build(y,RB))continue;Sc s=ev(y);bJ=max(bJ,s.J);bR=max(bR,s.ratio);if(s.open>1e-9){nopen++;bJopen=max(bJopen,s.J);bRopen=max(bRopen,s.ratio);}
   if(s.val>=cur.val||exp((s.val-cur.val)/Tm)>U()){cur=s;x=y;if(s.val>gb+1e-9){gb=s.val;gx=x;gs=s;}}}}
 printf("mode %d T %d-%d al %d: ev %ld open %ld | best J %.4f ratio %.4f | in open class: best J %.4f ratio %.4f | best state J %.4f ratio %.4f open %.4f T=%d host=",MODE,Tmin,Tmax,AL,nev,nopen,bJ,bR,bJopen,bRopen,gs.J,gs.ratio,gs.open,gx.T);for(int i=0;i<gx.T;i++)putchar(gx.h[i]<10?'a'+gx.h[i]:'X'+gx.h[i]-10);printf(" strings:");for(int i=0;i<gx.m;i++){printf(" ");for(int q=0;q<gx.l[i];q++){int t=(gx.s[i]+q)%gx.T;putchar(gx.h[t]<10?'a'+gx.h[t]:'X'+gx.h[t]-10);}}puts("");}
