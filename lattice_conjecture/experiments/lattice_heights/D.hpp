#include "W.hpp"
static inline int sgn(int c){return c&1?-1:1;}
static bool hasU(const Word&w){int n=w.size();for(int i=0;i<n;i++)if(w[(i+2)%n]==(w[i]^1))return true;return false;}
struct Dg{ unordered_map<long,int> pos; vector<array<int,3>> V;
 static long key(int x,int y,int z){return ((long)(x+500)*1000+(y+500))*1000+z+500;}
 void set(const Word&w){int n=w.size();V.resize(n);pos.clear();array<int,3>p={0,0,0};for(int i=0;i<n;i++){V[i]=p;pos[key(p[0],p[1],p[2])]=i;p[w[i]/2]+=sgn(w[i]);}}
 // returns 8*B
 int B(const Word&w,int A){int n=w.size(),h=(A+1)%3;auto at=[&](int i){return (int)w[((i%n)+n)%n];};auto in=[&](int i){return at(i)/2!=A;};
  auto q=[&](int a,int b){return a==b?0:(a/2==h?1:-1)*sgn(a)*sgn(b);};int E=0,T=0,C2=0;
  for(int i=0;i<n;i++){if(!in(i)){E++;if(in(i-1)){int l=0;while(!in(i+l))l++;int a=at(i-1),c=at(i+l),s=0;if(in(i-2))s+=q(at(i-2),a);if(in(i+l+1))s+=q(c,at(i+l+1));if(a/2==c/2){if(a==c)T+=max(0,abs(s)-2*l);}else T+=max(0,abs(s+2*q(a,c))-2*l);}}
   else if(in(i-1)&&in(i+1))T+=abs(q(at(i-1),at(i))+q(at(i),at(i+1)));}
  for(int i=0;i<n;i++){if(!in(i))continue;auto u=V[i];u[A]++;auto f=pos.find(key(u[0],u[1],u[2]));if(f==pos.end())continue;int j=f->second;
   for(int d=1;d>=-1;d-=2){auto tf=[&](int r){return d==1?at(j+r):at(j-1-r)^1;};if(tf(0)!=at(i))continue;int bs=at(i-1)^1,bt=d==1?at(j-1)^1:at(j);if(bs==bt)continue;int r=0;while(r<n&&tf(r)==at(i+r)&&at(i+r)/2!=A)r++;
    int fs=at(i+r),ft=tf(r);if(bs/2==A||bt/2==A||fs/2==A||ft/2==A)continue;int e1=at(i),er=at(i+r-1);int is=q(bs^1,e1),it=q(bt^1,e1),os=q(er,fs),ot=q(er,ft);if((it<is)==(ot>os))continue;
    int cum=0,lo=min(-is,-it),hi=max(-is,-it);for(int m=0;m+1<r;m++){int nx=cum+2*q(at(i+m),at(i+m+1));int mid=(cum+nx)/2;lo=min(lo,mid);hi=max(hi,mid);cum=nx;}lo=min(lo,cum+min(os,ot));hi=max(hi,cum+max(os,ot));if(hi-lo<2)C2+=2-(hi-lo);}}
  return 4*E+2*T+2*C2;}
 int S(const Word&w){set(w);return B(w,0)+B(w,1)+B(w,2);} };
