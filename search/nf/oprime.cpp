// (O'): MGREEDY cycles; sum over cycles of max edge overlap <= OPT + W ?  also tests the (O) original and 'k edges' variants.
#include <bits/stdc++.h>
using namespace std; mt19937 rng; typedef vector<string> VS;
int ov(const string&a,const string&b){for(int l=min(a.size(),b.size())-1;l>0;l--)if(a.compare(a.size()-l,l,b,0,l)==0)return l;return 0;}
int n,o[14][14],L; VS cur_;
int optAll(){static int d[1<<13][13];int F=1<<n;for(int m=0;m<F;m++)for(int i=0;i<n;i++)d[m][i]=-1;for(int i=0;i<n;i++)d[1<<i][i]=0;int r=0;for(int m=1;m<F;m++)for(int i=0;i<n;i++)if(d[m][i]>=0){if(m==F-1)r=max(r,d[m][i]);for(int j=0;j<n;j++)if(!(m>>j&1))d[m|1<<j][j]=max(d[m|1<<j][j],d[m][i]+o[i][j]);}return L-r;}
struct R{int W,Omin,Omax,Osum,O2;};
R mg(){vector<array<int,4>>ed;for(int i=0;i<n;i++)for(int j=0;j<n;j++)ed.push_back({-o[i][j],(int)(rng()%100000),i,j});sort(ed.begin(),ed.end());
  vector<int>mo(n,-1),mi(n,-1);for(auto&e:ed){int a=e[2],b=e[3];if(mo[a]>=0||mi[b]>=0)continue;mo[a]=b;mi[b]=a;}
  R r{L,0,0,0,0};vector<char>s(n,0);for(int i=0;i<n;i++)if(!s[i]){int x=i;vector<int>v;while(!s[x]){s[x]=1;v.push_back(o[x][mo[x]]);x=mo[x];}sort(v.begin(),v.end());for(int q:v)r.W-=q;r.Omin+=v[0];r.Omax+=v.back();r.O2+=v.size()>1?v[v.size()-2]:v[0];
    // best of sum - max over subset of m edges minus ... variant: m=3 charge = sum of two smallest of top 3
    int k=v.size();if(k>=3)r.Osum+=v[k-2]+v[k-3];else r.Osum+=v[0];}
  return r;}
bool okset(VS&v){for(size_t i=0;i<v.size();i++)for(size_t j=0;j<v.size();j++)if(i!=j&&v[j].find(v[i])!=string::npos)return false;return true;}
int main(int c,char**a){double secs=atof(a[1]);rng.seed(atoi(a[2]));int mn=atoi(a[3]),ml=atoi(a[4]),al=atoi(a[5]),mode=atoi(a[6]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto rs=[&]{string s;int l=2+rng()%(ml-1);while(l--)s+='a'+rng()%al;return s;};long N=0;int b1=-1e9,b2=-1e9,b3=-1e9,b4=-1e9;string s2,s3,s4;
 auto eval=[&](VS&v)->double{n=v.size();cur_=v;L=0;for(auto&s:v)L+=s.size();for(int i=0;i<n;i++)for(int j=0;j<n;j++)o[i][j]=ov(v[i],v[j]);int O=optAll();double best=-1e9;for(int t=0;t<4;t++){R r=mg();N++;auto f=[&](int val,int&b,string&s){if(val>b){b=val;s="";for(auto&q:v)s+=" "+q;s+=" OPT="+to_string(O)+" W="+to_string(r.W);}};string d;f(r.Omin-O-r.W,b1,d);f(r.Omax-O-r.W,b2,s2);f(r.O2-O-r.W,b4,s4);f(r.Osum-O-r.W,b3,s3);
   double val=mode==0?r.Omax-O-r.W:mode==1?r.Osum-O-r.W:mode==2?(double)(r.Omax-O-r.W)/O:r.O2-O-r.W;best=max(best,val);}return best;};
 while(el()<secs){VS v;do{v.clear();int k=2+rng()%(mn-1);while(k--)v.push_back(rs());}while(!okset(v));double cur=eval(v);
  for(int it=0;it<4000&&el()<secs;it++){double Tm=(mode==2?0.1:1.5)*(1-it/4000.)+1e-6;VS y=v;int z=rng()%6;int i=rng()%y.size();string&s=y[i];
   if(z==0&&(int)y.size()<mn)y.push_back(rs());else if(z==1&&y.size()>2)y.erase(y.begin()+i);else if(z==2)s[rng()%s.size()]='a'+rng()%al;else if(z==3&&(int)s.size()<ml){if(rng()%2)s+='a'+rng()%al;else s=string(1,'a'+rng()%al)+s;}else if(z==4&&s.size()>2){if(rng()%2)s.pop_back();else s.erase(0,1);}else s=rs();
   if(!okset(y))continue;double q=eval(y);if(q>=cur||exp((q-cur)/Tm)*4294967295.>rng()){cur=q;v=y;}}}
 printf("evals %ld | (O) excess %d | (O') max edge excess %d :%s | second-largest edge excess %d :%s | two-edge excess %d :%s\n",N,b1,b2,s2.c_str(),b4,s4.c_str(),b3,s3.c_str());}
