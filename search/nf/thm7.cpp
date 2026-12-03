// Step-level test (no start slack): N0 = paths of the cycles in B. PsiD = ||N0|| + OPT(N0 u strings of other cycles), PsiB = ||N0|| + OPT(N0).
// excess1 = 2G - PsiD - sum_other(2w+min(charge,w)) ; excess0 = the same with PsiB. Positive excess1 (in open runs) = the ledger started at N0 cannot give (SHARP).
#include <bits/stdc++.h>
using namespace std; mt19937_64 rng;int E0=getenv("E0")?1:0; typedef vector<string> VS;
int ov(const string&a,const string&b){for(int l=min(a.size(),b.size())-1;l>0;l--)if(a.compare(a.size()-l,l,b,0,l)==0)return l;return 0;}
int n,o[16][16],L; VS S;
int opt(const VS&v){int k=v.size();if(!k)return 0;static int d[1<<12][12],q[12][12];int LL=0;for(int i=0;i<k;i++){LL+=v[i].size();for(int j=0;j<k;j++)q[i][j]=i==j?0:ov(v[i],v[j]);}int F=1<<k;for(int m=0;m<F;m++)for(int i=0;i<k;i++)d[m][i]=-1;for(int i=0;i<k;i++)d[1<<i][i]=0;int r=0;
 for(int m=1;m<F;m++)for(int i=0;i<k;i++)if(d[m][i]>=0){if(m==F-1)r=max(r,d[m][i]);for(int j=0;j<k;j++)if(!(m>>j&1))d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+q[i][j]);}return LL-r;}
struct Res{int G,W,nB,e1,e0,sumo,open,m,chg,wopen;double val;int maxm;};
Res run(){vector<array<int,4>>ed;for(int i=0;i<n;i++)for(int j=0;j<n;j++)ed.push_back({-o[i][j],(int)(rng()%100000),i,j});sort(ed.begin(),ed.end());
 vector<int>out(n,-1),in(n,-1),fst(n),lst(n);iota(fst.begin(),fst.end(),0);lst=fst;vector<int>mo(n,-1),mi(n,-1);int tot=0;vector<vector<int>>pos(n,vector<int>(n));int k=0;
 for(auto&e:ed){int a=e[2],b=e[3];pos[a][b]=k++;if(mo[a]<0&&mi[b]<0){mo[a]=b;mi[b]=a;}if(out[a]>=0||in[b]>=0||fst[a]==b)continue;out[a]=b;in[b]=a;tot+=o[a][b];int s=fst[a],t=lst[b];lst[s]=t;fst[t]=s;}
 Res r{};r.G=L-tot;vector<char>seen(n);VS N0,other;int NN=0,pay=0;
 for(int i=0;i<n;i++)if(!seen[i]){int x=i,last=-1,ls=-1,cut=0,sm=0,mx=0,w=0;vector<int>mem;while(!seen[x]){seen[x]=1;mem.push_back(x);int v=o[x][mo[x]];w+=S[x].size()-v;if(pos[x][mo[x]]>last){last=pos[x][mo[x]];ls=x;}if(out[x]!=mo[x]){cut++;sm+=v;mx=max(mx,v);}x=mo[x];}
   r.W+=w;int oD=o[ls][mo[ls]];if(cut==1&&out[ls]!=mo[ls]){r.nB++;string z=S[mo[ls]];int y=mo[ls];while(y!=ls){int t=mo[y];z+=S[t].substr(o[y][t]);y=t;}N0.push_back(z);NN+=z.size();r.sumo+=oD;}
   else{for(int q:mem)other.push_back(S[q]);int ch=sm-mx;pay+=2*w+min(ch,max(w,oD));r.maxm=max(r.maxm,cut);if(ch>max(w,oD)){r.open++;r.chg+=ch;r.wopen+=w;}}}
 int p0=opt(N0);VS a=N0;for(auto&s:other)a.push_back(s);int p1=opt(a);r.e1=2*r.G-NN-p1-pay;r.e0=2*r.G-NN-p0-pay;return r;}
bool okset(VS&v){for(size_t i=0;i<v.size();i++)for(size_t j=0;j<v.size();j++)if(i!=j&&v[j].find(v[i])!=string::npos)return false;return true;}
int main(int c,char**a){double secs=atof(a[1]);rng.seed(atoi(a[2]));int mn=atoi(a[3]),ml=atoi(a[4]),al=atoi(a[5]),K=atoi(a[6]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 string P=a[7]; // root of D
 vector<VS> SEED;{ifstream f(getenv("SEEDF"));string l;while(getline(f,l)){stringstream ss(l);VS v;string t;while(ss>>t)v.push_back(t);SEED.push_back(v);}}
 long runs=0,op=0,pos1=0;int b1=-99999,b0=-99999,b1all=-99999;string s1,s0;
 auto rw=[&](int l){string s;while(l--)s+='a'+rng()%al;return s;};auto run_=[&](int l){string t;int s=rng()%P.size();for(int i=0;i<l;i++)t+=P[(s+i)%P.size()];return t;};
 auto piece=[&]{int l=K+(int)(rng()%5)-2;return run_(max(1,l));};
 auto rs=[&]{int z=rng()%5;if(z==0)return run_(K+1+rng()%3);if(z==1)return piece()+rw(1+rng()%4)+piece();if(z==2){string u=piece()+rw(rng()%3)+piece();return u+rw(1+rng()%3)+u;}if(z==3){string u=piece();return u+rw(1+rng()%3)+u;}return rw(2+rng()%ml);};
 auto show=[&](VS&v,Res&r){string s;for(auto&x:v)s+=" "+x;s+=" | G="+to_string(r.G)+" W="+to_string(r.W)+" nB="+to_string(r.nB)+" open="+to_string(r.open)+" chg="+to_string(r.chg)+" w="+to_string(r.wopen)+" m="+to_string(r.maxm)+" e0="+to_string(r.e0)+" e1="+to_string(r.e1);return s;};
 auto eval=[&](VS&v)->double{n=v.size();S=v;L=0;for(auto&s:v)L+=s.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)o[i][j]=ov(v[i],v[j]);double best=-1e6;
  for(int t=0;t<6;t++){Res r=run();runs++;b1all=max(b1all,r.e1);if(r.open){op++;if(r.e1>0)pos1++;if(r.e1>b1){b1=r.e1;s1=show(v,r);}if(r.e0>b0){b0=r.e0;s0=show(v,r);}}best=max(best,r.open?(double)(E0?r.e0:r.e1):(double)min(0,r.maxm>=2?0:-20)-40+0.2*r.e1);}return best;};
 if(getenv("ONE")){VS v;stringstream ss(getenv("ONE"));string t;while(ss>>t)v.push_back(t);for(int q=0;q<3000;q++)eval(v);}
 else while(el()<secs){VS v;do{v=SEED[rng()%SEED.size()];int k=rng()%4;while(k--&&(int)v.size()<mn)v.push_back(rs());}while(!okset(v));double cur=eval(v);
  for(int it=0;it<3000&&el()<secs;it++){double Tm=1.5*(1-it/3000.)+1e-6;VS y=v;int z=rng()%6;int i=rng()%y.size();string&s=y[i];
   if(z==0&&(int)y.size()<mn)y.push_back(rs());else if(z==1&&y.size()>3)y.erase(y.begin()+i);else if(z==2)s[rng()%s.size()]='a'+rng()%al;else if(z==3&&(int)s.size()<max(ml,8*K)){if(rng()%2)s+='a'+rng()%al;else s=string(1,'a'+rng()%al)+s;}else if(z==4&&s.size()>2){if(rng()%2)s.pop_back();else s.erase(0,1);}else s=rs();
   if(!okset(y))continue;double q=eval(y);if(q>=cur||exp((q-cur)/Tm)*1.8446744073709552e19>rng()){cur=q;v=y;}}}
 printf("root %s K=%d runs %ld open %ld open&e1>0 %ld | best e1 anywhere %d\n  best e1 (open) %d:%s\n  best e0 (open) %d:%s\n",P.c_str(),K,runs,op,pos1,b1all,b1,s1.c_str(),b0,s0.c_str());}
