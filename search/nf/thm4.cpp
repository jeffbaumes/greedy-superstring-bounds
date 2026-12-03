// Tests Theorem 3: 2G <= OPT(S_B)+2W+sum_{B} o_D + sum_{m>=2}(sum_R o - max_R o), plus simulation of the virtual-node structure.
#include <bits/stdc++.h>
using namespace std; mt19937 rng; typedef vector<string> VS;
int ov(const string&a,const string&b){for(int l=min(a.size(),b.size())-1;l>0;l--)if(a.compare(a.size()-l,l,b,0,l)==0)return l;return 0;}
int n,o[14][14],L; VS cur_;
int optSub(int mask){static int d[1<<12][12];vector<int>id;int LL=0;for(int i=0;i<n;i++)if(mask>>i&1){id.push_back(i);LL+=cur_[i].size();}int k=id.size();if(!k)return 0;int F=1<<k;for(int m=0;m<F;m++)for(int i=0;i<k;i++)d[m][i]=-1;for(int i=0;i<k;i++)d[1<<i][i]=0;int r=0;for(int m=1;m<F;m++)for(int i=0;i<k;i++)if(d[m][i]>=0){if(m==F-1)r=max(r,d[m][i]);for(int j=0;j<k;j++)if(!(m>>j&1))d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+o[id[i]][id[j]]);}return LL-r;}
struct Res{int G,W,OM,maskB,OB,chg,maxm,bad,viol;long two,twoBad;int sharp=0;};
Res run(){vector<array<int,4>>ed;for(int i=0;i<n;i++)for(int j=0;j<n;j++)ed.push_back({-o[i][j],(int)(rng()%100000),i,j});sort(ed.begin(),ed.end());
  vector<int>out(n,-1),in(n,-1),fst(n),lst(n);iota(fst.begin(),fst.end(),0);lst=fst;vector<vector<char>>GE(n,vector<char>(n,0));int tot=0;
  for(auto&e:ed){int a=e[2],b=e[3];if(out[a]>=0||in[b]>=0||fst[a]==b)continue;out[a]=b;in[b]=a;tot+=o[a][b];GE[a][b]=1;int s=fst[a],t=lst[b];lst[s]=t;fst[t]=s;}
  vector<vector<int>>pos(n,vector<int>(n));for(size_t i=0;i<ed.size();i++)pos[ed[i][2]][ed[i][3]]=i;
  vector<int>mo(n,-1),mi(n,-1);for(auto&e:ed){int a=e[2],b=e[3];if(mo[a]>=0||mi[b]>=0)continue;mo[a]=b;mi[b]=a;}
  Res r{L-tot,L,0,0,0,0,0,0,0,0,0};vector<int>cyc(n,-1);int nc=0;vector<char>isB;vector<int>mD;
  for(int i=0;i<n;i++)if(cyc[i]<0){int x=i,mr=0,last=-1,oD=0,sr=0,mx=0,wd=0,mnr=1e9;bool lastCut=false;vector<int>cut;vector<int>mem;while(cyc[x]<0){cyc[x]=nc;mem.push_back(x);int w=o[x][mo[x]];wd+=cur_[x].size()-w;int p=pos[x][mo[x]];bool rj=!GE[x][mo[x]];if(p>last){last=p;oD=w;lastCut=rj;}if(rj){mr++;sr+=w;mx=max(mx,w);mnr=min(mnr,w);}x=mo[x];}
    r.W-=0;r.OM+=oD;r.maxm=max(r.maxm,mr);bool B=mr==1&&lastCut;isB.push_back(B);mD.push_back(mr);if(B){r.OB+=oD;for(int z:mem)r.maskB|=1<<z;}if(mr>=2){r.chg+=min(sr-mx,wd);r.sharp+=(sr-mx>wd);if(mr==2)r.two=max(r.two,(long)(sr-mx-max(oD,wd))+1000);if(mr==2&&sr-mx>max(oD,wd))r.bad|=4;if(mr>=3)r.twoBad=max(r.twoBad,(long)(sr-mx-max(oD,wd))+1000);if(sr-mx>oD)r.bad|=1;if(sr-mx>max(oD,wd)){r.bad|=2;}}nc++;}
  int w=0;for(int i=0;i<n;i++)w+=o[i][mo[i]];r.W=L-w;
  // simulate virtual structure: nx = links (real G∩M of entered cycles contracted, E2 edges, virtual R edges unsplit)
  vector<int>vn(n,-1),vp(n,-1);vector<char>entered(nc,0);vector<vector<char>>split(n,vector<char>(n,0));
  auto enter=[&](int D,int cy,int cb){entered[D]=1;for(int x=0;x<n;x++)if(cyc[x]==D){if(x==cy&&mo[x]==cb)continue;vn[x]=mo[x];vp[mo[x]]=x;}};
  for(int D=0;D<nc;D++)if(isB[D]){for(int x=0;x<n;x++)if(cyc[x]==D&&!GE[x][mo[x]]){enter(D,x,mo[x]);break;}}
  auto end_=[&](int x){int c=0;while(vn[x]>=0&&c++<50)x=vn[x];return x;};auto start_=[&](int x){int c=0;while(vp[x]>=0&&c++<50)x=vp[x];return x;};
  for(auto&e:ed){int a=e[2],b=e[3];if(!GE[a][b]||mo[a]==b)continue;int p=pos[a][b];
    // claim: unsplit virtual edges come after e
    for(int x=0;x<n;x++)if(vn[x]==mo[x]&&vn[x]>=0&&!GE[x][mo[x]]&&pos[x][mo[x]]<p)r.viol|=1;
    bool aout=entered[cyc[a]]&&vn[a]<0,bout=entered[cyc[b]]&&vp[b]<0;if(!aout&&!bout){r.viol|=2;break;}
    if(!entered[cyc[a]]||!entered[cyc[b]]){ // entry
      if(!entered[cyc[a]]){if(pos[a][mo[a]]<p)r.viol|=4;enter(cyc[a],a,mo[a]);}else{if(pos[mi[b]][b]<p)r.viol|=4;enter(cyc[b],mi[b],b);}
      vn[a]=b;vp[b]=a;continue;}
    if(vn[a]>=0){vp[vn[a]]=-1;vn[a]=-1;}if(vp[b]>=0){vn[vp[b]]=-1;vp[b]=-1;}
    // would adding a->b close a cycle in the virtual structure?
    if(start_(a)==b||end_(b)==a){// break smallest virtual edge on path b..a
      int x=b,best=-1;while(x!=a){int y=vn[x];if(mo[x]==y&&!GE[x][y]&&(best<0||o[x][y]<o[best][mo[best]]))best=x;x=y;}if(best<0){r.viol|=8;break;}vp[vn[best]]=-1;vn[best]=-1;}
    vn[a]=b;vp[b]=a;}
  for(int D=0;D<nc;D++)if(!entered[D])r.viol|=16; for(int x=0;x<n;x++)if(vn[x]!=out[x]&&nc>1)r.viol|=32;
  return r;}
bool okset(VS&v){for(size_t i=0;i<v.size();i++)for(size_t j=0;j<v.size();j++)if(i!=j&&v[j].find(v[i])!=string::npos)return false;return true;}
int main(int c,char**a){double secs=atof(a[1]);rng.seed(atoi(a[2]));int mn=atoi(a[3]),ml=atoi(a[4]),al=atoi(a[5]);int mode=atoi(a[6]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto rs=[&]{string s;int l=2+rng()%(ml-1);while(l--)s+='a'+rng()%al;return s;};int wb=0,bs=-1e9;long ns=0;string sw;long b4=0,bt=-99;int bJ4=-1e9;string s4;long runs=0,multi=0,m3=0,bad1=0,bad2=0,viol=0,vT=0,vJ=0;int vmask=0,bT=-1e9,bTm=-1e9,bJ1=-1e9,bJ2=-1e9;string sj;
 auto eval=[&](VS&v)->double{n=v.size();cur_=v;L=0;for(auto&s:v)L+=s.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)o[i][j]=ov(v[i],v[j]);int O=optSub((1<<n)-1);double best=-1e6;
   for(int t=0;t<8;t++){Res r=run();runs++;if(r.viol){viol++;vmask|=r.viol;}int jm=2*r.G-2*r.W-r.OM-O;if(jm>-2)vJ++;
     if(r.maxm>=2){multi++;if(r.maxm>=3)m3++;}
     int th=2*r.G-2*r.W-r.OB-r.chg-optSub(r.maskB);if(th>0){vT++;if(th>wb){wb=th;sw="";for(auto&s:v)sw+=" "+s;sw+=" G="+to_string(r.G)+" W="+to_string(r.W);}}if(r.sharp){ns++;bs=max(bs,th);}if(mode==5)best=max(best,(double)(r.sharp?th:-60+min(0L,r.two-1000)));bT=max(bT,th);if(r.maxm>=2)bTm=max(bTm,th);
     if(r.bad&4){b4++;if(jm>bJ4){bJ4=jm;s4="";for(auto&s:v)s4+=" "+s;s4+=" G="+to_string(r.G)+" W="+to_string(r.W)+" OM="+to_string(r.OM)+" OPT="+to_string(O);}}if(mode==3)best=max(best,(double)(r.two?r.two-1000:-60));if(mode==4)best=max(best,(double)((r.bad&4)?jm:r.two?r.two-1000-80:-160));bt=max(bt,r.two?r.two-1000:-99L);if(r.bad&1){bad1++;if(jm>bJ1){bJ1=jm;}}
     if(r.bad&2){bad2++;if(jm>bJ2){bJ2=jm;sj="";for(auto&s:v)sj+=" "+s;sj+=" G="+to_string(r.G)+" W="+to_string(r.W)+" OM="+to_string(r.OM)+" OPT="+to_string(O);}}
     if(mode==0)best=max(best,(double)(r.maxm>=2?th:-50));else if(mode==1)best=max(best,(double)((r.bad&1)?jm:-60));else if(mode==2)best=max(best,(double)((r.bad&2)?jm:-60));}
   return best;};
 vector<VS> seeds;{ifstream f(getenv("SEEDS")?getenv("SEEDS"):"/dev/null");string l;while(getline(f,l)){stringstream ss(l);VS v;string t;while(ss>>t)v.push_back(t);if(v.size()>2)seeds.push_back(v);}}
 while(el()<secs){VS v;if(!seeds.empty()){v=seeds[rng()%seeds.size()];}else do{v.clear();int k=4+rng()%(mn-3);while(k--)v.push_back(rs());}while(!okset(v));double cur=eval(v);
  for(int it=0;it<3000&&el()<secs;it++){double Tm=1.5*(1-it/3000.)+1e-6;VS y=v;int z=rng()%6;int i=rng()%y.size();string&s=y[i];
   if(z==0&&(int)y.size()<mn)y.push_back(rs());else if(z==1&&y.size()>3)y.erase(y.begin()+i);else if(z==2)s[rng()%s.size()]='a'+rng()%al;else if(z==3&&(int)s.size()<max(ml,40)){if(rng()%2)s+='a'+rng()%al;else s=string(1,'a'+rng()%al)+s;}else if(z==4&&s.size()>2){if(rng()%2)s.pop_back();else s.erase(0,1);}else s=rs();
   if(!okset(y))continue;double q=eval(y);if(q>=cur||exp((q-cur)/Tm)*4294967295.>rng()){cur=q;v=y;}}}
 printf("SHARP(min(charge,w)): violations %ld worst %d :%s; runs where w<charge: %ld, best excess there %d\n",vT,wb,sw.c_str(),ns,bs);printf("m=2 bad runs %ld, best (min cut - max(oD,w)) %ld, best JM excess there %d :%s | ",b4,bt,bJ4,s4.c_str());printf("runs %ld multi %ld (m>=3 %ld) | structure violations %ld mask %d | Thm3 violations %ld, max excess %d (multi %d) | JM viol %ld | charge>o_D: %ld runs, best JM excess %d | charge>max(o_D,w): %ld runs, best %d :%s\n",runs,multi,m3,viol,vmask,vT,bT,bTm,vJ,bad1,bJ1,bad2,bJ2,sj.c_str());}
