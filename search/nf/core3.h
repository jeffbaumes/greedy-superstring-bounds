// Coupled greedy / MGREEDY on a set given by overlap matrix; exact integer arithmetic (long long lengths).
#pragma once
static ll KLC=1LL<<60;
static const char*PF=nullptr; // 1 = private filler
struct Met{ll pch=0,pex=0;ll G,W,OM,open,openN,chg,B;int hi;ll gd;ll sharp;ll charge;};
struct CEd{ll o;int p,a,b;};
template<class OV,class SO,class LEN,class PR> static Met metrics(const int*id,int n,OV ov,SO so,LEN len,PR pr,ll floor_){
  static vector<CEd> ed;ed.clear();Met r;r.G=r.W=r.OM=r.open=r.openN=r.chg=r.B=r.gd=r.sharp=r.charge=0;r.hi=n;for(int x=0;x<n;x++){r.G+=len(id[x]);for(int y=0;y<n;y++){ll o=x==y?so(id[x]):ov(id[x],id[y]);if(o>floor_)ed.push_back({o,pr(id[x],id[y]),x,y});}}
  r.W=r.G;sort(ed.begin(),ed.end(),[](const CEd&a,const CEd&b){if(a.o!=b.o)return a.o>b.o;if(a.p!=b.p)return a.p>b.p;return a.a!=b.a?a.a<b.a:a.b<b.b;});
  static int go[256],gi[256],fs[256],ls[256],mo[256],mi[256];static ll mw[256];static int mp[256];for(int x=0;x<n;x++){go[x]=gi[x]=mo[x]=mi[x]=-1;fs[x]=ls[x]=x;mw[x]=0;mp[x]=1<<30;}
  int k=0;for(auto&e:ed){k++;if(go[e.a]<0&&gi[e.b]<0&&fs[e.a]!=e.b){go[e.a]=e.b;gi[e.b]=e.a;r.G-=e.o;if(e.o>KLC)r.hi--;int s=fs[e.a],t=ls[e.b];ls[s]=t;fs[t]=s;}
    if(mo[e.a]<0&&mi[e.b]<0){mo[e.a]=e.b;mi[e.b]=e.a;mw[e.a]=e.o;mp[e.a]=k;r.W-=e.o;}}
  // complete M with zero edges arbitrarily: open M-paths each form one cycle closed at overlap 0 (all zero edges); cut edges of overlap 0 cost nothing
  static char sn[256];for(int x=0;x<n;x++)sn[x]=0;
  for(int x=0;x<n;x++)if(!sn[x]){int s=x;while(mi[s]>=0&&mi[s]!=x)s=mi[s];bool closed=mi[s]>=0;if(closed)s=x;ll wd=0,sum=0,mx=0,oD=0;int last=-1,cut=0;bool pf=false;bool lastcut=false;int y=s;while(1){sn[y]=1;if(PF&&PF[id[y]])pf=true;wd+=len(id[y])-mw[y];if(mo[y]>=0){bool c=go[y]!=mo[y];if(mp[y]>last){last=mp[y];oD=mw[y];lastcut=c;}if(c){cut++;sum+=mw[y];mx=max(mx,mw[y]);}}else{oD=0;last=1<<30;lastcut=true;cut++;}
      if(mo[y]<0||mo[y]==s)break;y=mo[y];}
    r.OM+=oD;if(cut>=2){ll ch=sum-mx;if(pf){r.pch+=ch;r.pex+=max(0LL,ch-max(oD,wd));}r.sharp+=2*wd+min(ch,wd);r.charge+=2*wd+ch;r.chg+=ch;ll t=max(oD,wd);r.gd+=min(ch,t+t/6);if(ch>t){r.open+=ch-t;r.openN++;}}else if(lastcut){r.B+=oD;r.sharp+=2*wd+oD;r.charge+=2*wd+oD;}else{r.sharp+=2*wd;r.charge+=2*wd;}}
  return r;}
