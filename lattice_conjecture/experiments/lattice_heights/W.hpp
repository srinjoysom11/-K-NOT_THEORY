#pragma once
#include <bits/stdc++.h>
using namespace std;
static const int DX[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}}; static const char*LT="ewnsud";
typedef vector<char> Word;
struct MF{ // small dinic
  struct E{int t,c,r;}; vector<vector<E>> g; vector<int> lv,it; int n;
  void init(int N){n=N; if((int)g.size()<N)g.resize(N); for(int i=0;i<N;i++)g[i].clear(); lv.resize(N);it.resize(N);}
  void add(int a,int b,int c,int d=0){g[a].push_back({b,c,(int)g[b].size()});g[b].push_back({a,d,(int)g[a].size()-1});}
  int dfs(int u,int t,int f){if(u==t)return f;for(int&i=it[u];i<(int)g[u].size();i++){E&e=g[u][i];if(e.c>0&&lv[e.t]==lv[u]+1){int d=dfs(e.t,t,min(f,e.c));if(d){e.c-=d;g[e.t][e.r].c+=d;return d;}}}return 0;}
  int flow(int s,int t){int F=0;for(;;){fill(lv.begin(),lv.begin()+n,-1);lv[s]=0;vector<int>q{s};for(size_t i=0;i<q.size();i++)for(auto&e:g[q[i]])if(e.c>0&&lv[e.t]<0){lv[e.t]=lv[q[i]]+1;q.push_back(e.t);}if(lv[t]<0)return F;fill(it.begin(),it.begin()+n,0);int f;while((f=dfs(s,t,1e9)))F+=f;}}
};
struct St{int t,s,z,line,lo,hi;};
static MF mf; static bool ADJ=false; // ADJ: also constrain consecutive sticks
// all heights doubled: x even, y odd. returns 2*cost (sum |dH2 - tau2| /2 ->) : value V=sum|H2_{j+1}-H2_j-t2_j| ; cost=V/4
static int solve(const vector<St>&S,const vector<int>&tau2,const vector<pair<int,int>>&con,int sg,vector<int>&H){
  int m=S.size(); 
  auto cost=[&](){int c=0;for(int j=0;j<m;j++)c+=abs(H[(j+1)%m]-H[j]-sg*tau2[j]);return c;};
  int cur=cost(); int fails=0,dir=2; 
  while(fails<2){ // move set S by dir; variable 1=move
    mf.init(m+2);int s=m,t=m+1; vector<int> un(m,0); // un[i]= cost of 1 minus cost of 0
    for(int j=0;j<m;j++){int k=(j+1)%m; if(k==j)continue; int d=H[k]-H[j]-sg*tau2[j]; int A=abs(d),B=abs(d+dir),C=abs(d-dir); // (0,0)=A (k only)=B (j only)=C (1,1)=A
      // theta: A + (C-A)xj + (A-C)xk + (B+C-2A)(1-xj)xk
      un[j]+=C-A; un[k]+=A-C; int w=B+C-2*A; if(w>0)mf.add(k,j,w); } // cut k in S-side(1), j in 0
    for(auto&c:con){ int g=H[c.second]-H[c.first]; // need >=1
      if(dir>0){ if(g-dir<1) mf.add(c.first,c.second,1000000);} else { if(g+dir<1) mf.add(c.second,c.first,1000000);} }
    int base=0; for(int i=0;i<m;i++){ if(un[i]<0){base+=un[i];mf.add(s,i,-un[i]);} else if(un[i]>0)mf.add(i,t,un[i]); }
    int f=mf.flow(s,t); if(base+f<0){ int cnt=0; for(int i=0;i<m;i++)if(mf.lv[i]>=0){H[i]+=dir;cnt++;} int c=cost(); if(c>=cur){fprintf(stderr,"bug %d %d %d\n",cur,c,base+f);exit(1);} cur=c; fails=0; }
    else {fails++;dir=-dir;}
  } return cur; }
static int W4(const Word&w,int ax,int sweeps=1){ // returns 4*W, or -1
  int n=w.size(),h=(ax+1)%3,k=(ax+2)%3; int r=0;while(w[r]/2==w[(r+n-1)%n]/2)r++;
  static vector<St> S; S.clear(); int p[3]={0,0,0}; bool brk=true;
  for(int i=0;i<n;i++){int c=w[(r+i)%n],a=c/2,s=c%2?-1:1;int q[3]={p[0],p[1],p[2]};q[a]+=s;
    if(a!=ax){int t=a==h?0:1;int co=a,ln=t?h:k; if(!brk&&S.back().t==t){S.back().lo=min(S.back().lo,q[co]);S.back().hi=max(S.back().hi,q[co]);}
      else S.push_back({t,s,p[ax],p[ln],min(p[co],q[co]),max(p[co],q[co])}); brk=false;} else brk=true;
    copy(q,q+3,p);}
  int m=S.size(); if(m<2)return -1; vector<int> tau(m),U; vector<pair<int,int>> con;
  for(int j=0;j<m;j++){auto&a=S[j],&b=S[(j+1)%m]; if(a.t==b.t){tau[j]=a.s==b.s?0:2;if(tau[j])U.push_back(j);} else tau[j]=(a.t==0?1:-1)*a.s*b.s;}
  for(int i=0;i<m;i++)if(S[i].t==0)for(int j=0;j<m;j++)if(S[j].t==1&&S[i].z!=S[j].z){ if(!ADJ&&(j==(i+1)%m||i==(j+1)%m))continue;
    if(S[i].lo<=S[j].line&&S[j].line<=S[i].hi&&S[j].lo<=S[i].line&&S[i].line<=S[j].hi)con.push_back(S[i].z<S[j].z?make_pair(i,j):make_pair(j,i));}
  vector<int> H1(m),H2(m); for(int i=0;i<m;i++){int z=S[i].z+1000; H1[i]=H2[i]=((z+S[i].t)%2)?z-1:z;}
  int a=solve(S,tau,con,1,H1),b=solve(S,tau,con,-1,H2),best=a+b; 
  for(int it=0;it<sweeps;it++){bool imp=false;for(int j:U){tau[j]*=-1;auto G1=H1,G2=H2;int c=solve(S,tau,con,1,G1)+solve(S,tau,con,-1,G2);if(c<best){best=c;H1=G1;H2=G2;imp=true;}else tau[j]*=-1;} if(!imp)break;}
  return best; }
struct Walk{ mt19937_64 g; Word w; int cap; Walk(int s):g(s){}
  static bool ok(const Word&w){set<array<int,3>>S;array<int,3>p={0,0,0};for(char c:w){for(int q=0;q<3;q++)p[q]+=DX[(int)c][q];if(!S.insert(p).second)return false;}return p==array<int,3>{0,0,0};}
  bool step(Word&w){int n=w.size(),i=g()%n;int c=w[i],d=g()%6;if(d/2==c/2)return false;int pr=w[(i+n-1)%n],nx=w[(i+1)%n];bool A=pr==(d^1),B=nx==d;Word v;
    if(A&&B){if(n<=4)return false;for(int j=0;j<n;j++)if(j!=(i+n-1)%n&&j!=(i+1)%n)v.push_back(w[j]);}
    else if(A){v=w;v[(i+n-1)%n]=c;v[i]=d^1;} else if(B){v=w;v[i]=d;v[(i+1)%n]=c;}
    else {if(n+2>cap)return false;v=w;v[i]=d;v.insert(v.begin()+i+1,{(char)c,(char)(d^1)});}
    // local check
    array<int,3>p={0,0,0};static unordered_set<long>S;S.clear();for(char e:v){for(int q=0;q<3;q++)p[q]+=DX[(int)e][q];if(!S.insert(((long)p[0]+500)*1000000+(p[1]+500)*1000+p[2]+500).second)return false;}
    w=v;return true;}
};
static string str(const Word&w){string s;for(char c:w)s+=LT[(int)c];return s;} static Word word(const string&s){Word w;for(char c:s)w.push_back(strchr(LT,c)-LT);return w;}
