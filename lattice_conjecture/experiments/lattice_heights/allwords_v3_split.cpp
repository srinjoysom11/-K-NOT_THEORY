// Statement S for ALL words. Determinised automaton: per axis, a set of direction configurations with cost offsets.
// Dropping configurations only raises the computed price, so pruning (K, B) is safe. Integer arithmetic only.
#include <bits/stdc++.h>
using namespace std;
int SA=0; int G=2,K=6,B=40; size_t LIM=3000000;
int ax(int c){return c/2;} int sg(int c){return c&1?-1:1;}
int q(int a,int b,int A){return a==b?0:(ax(a)==(A+1)%3?1:-1)*sg(a)*sg(b);}
struct Op{int S,cs,M,lo,hi,val; auto t()const{return make_tuple(S,cs,lo,hi,M,-val);} bool operator<(const Op&o)const{return t()<o.t();} bool operator==(const Op&o)const{return t()==o.t();}};
struct Cf{int mode,o,has,t0,l; vector<Op> op; auto t()const{return tie(mode,o,has,t0,l,op);} bool operator<(const Cf&c)const{return t()<c.t();}};
typedef map<Cf,int> St; // configuration -> cost offset
void addOp(vector<Op>&v,Op e){ int mp=e.cs?max(G,2*G-SA):max(G,SA); mp+=G; if(e.val+mp<=0||e.hi-e.lo>=1000*G)return;
  for(auto&x:v)if(x.S==e.S&&x.cs==e.cs&&x.lo==e.lo&&x.hi==e.hi&&x.val>=e.val&&x.M<=e.M)return;
  v.erase(remove_if(v.begin(),v.end(),[&](const Op&x){return x.S==e.S&&x.cs==e.cs&&x.lo==e.lo&&x.hi==e.hi&&x.val<=e.val&&x.M>=e.M;}),v.end()); v.push_back(e);}
void put(St&n,Cf c,int v){sort(c.op.begin(),c.op.end());auto it=n.find(c);if(it==n.end())n.emplace(c,v);else it->second=min(it->second,v);}
bool dom(const Cf&c,int vc,const Cf&d,int vd){ // c at least as good as d for every future
  if(c.mode!=d.mode||c.has!=d.has||(c.t0==99)!=(d.t0==99)||c.l!=d.l)return false; int tc=abs(c.o-d.o)+(c.t0==99?0:abs(c.t0-d.t0)); if(vc+tc>vd)return false; int sl=(vd-vc-tc)/2;
  for(auto&e:c.op){int mp=e.cs?max(G,2*G-SA):max(G,SA); if(e.val-sl+mp<=0)continue; bool ok=false;for(auto&x:d.op)if(x.S==e.S&&x.cs>=e.cs&&x.lo==e.lo&&x.hi==e.hi&&x.M<=e.M&&x.val+sl>=e.val){ok=true;break;} if(!ok)return false;}
  return true;}
int norm(St&s){int m=1e9;for(auto&p:s)m=min(m,p.second);vector<pair<int,const Cf*>>v;for(auto&p:s)if(p.second-m<=K)v.push_back({p.second-m,&p.first});
  stable_sort(v.begin(),v.end(),[](auto&a,auto&b){return a.first!=b.first?a.first<b.first:a.second->op.size()<b.second->op.size();});
  vector<pair<int,const Cf*>>w;for(auto&p:v){bool d=0;for(auto&r:w)if(dom(*r.second,r.first,*p.second,p.first)){d=1;break;}if(!d)w.push_back(p);}
  if((int)w.size()>B)w.resize(B);St n;for(auto&p:w)n.emplace(*p.second,p.first);s.swap(n);return m;}
// next letter b; cur = current letter, x = last different letter
int stepAxis(St&s,int A,int cur,int x,int b){ St n;
 for(auto&[c,v]:s){
  if(ax(b)==A){ if(ax(cur)==A){Cf d=c;d.l=min(3,d.l+1);put(n,d,v);} // longer vertical run
   else {int T=c.t0!=99?max(0,abs(c.t0)-2*G*c.l):0; Cf d{1,c.has?c.o:0,0,99,1,{}};put(n,d,v+T);} continue;}
  if(ax(cur)==A){ // leave vertical run; last horizontal letter is x (if ax(x)==A impossible)
   Cf d{0,0,0,99,0,{}}; if(ax(x)==ax(b)&&x!=b){} else {d.t0=q(x,b,A)*2*G-c.o;d.l=c.l;if(c.l>=3){d.t0=99;d.l=0;}} put(n,d,v);continue;}
  int t=q(cur,b,A),lo,hi; if(t==0){lo=-G;hi=G;}else{lo=min(0,t*2*G);hi=max(0,t*2*G);}
  for(int off=lo;off<=hi;off++){
   int T=0; if(c.t0!=99)T=max(0,abs(c.t0+off)-2*G*c.l); else if(c.has)T=abs(off-c.o); if(T>K+4*G)continue;
   int f=0;
   for(auto&e:c.op){ if(t==-e.S)continue; int M=max(e.M,e.S*off); int psi=M-(e.lo+e.hi)/2; int nc=e.cs+(t==e.S); int base=nc==0?SA:nc==1?G:2*G-SA; int pay=max({0,base-psi,psi-G}); f=max(f,e.val+pay);}
   Cf d{0,off-t*2*G,1,99,0,{}};
   for(auto e:c.op){int h=e.S*t*2*G;e.M=max(e.M,e.S*off)-h;e.lo=min(e.lo-h,0);e.hi=max(e.hi-h,0);e.val-=f;addOp(d.op,e);}
   for(int S:{1,-1})if(t!=S){Op e{S,t==-S,S*(off-t*2*G),0,0,-f};addOp(d.op,e);}
   put(n,d,v+T+2*f);
  }}
 s.swap(n);return norm(s);}
St flip(const St&s){St n;for(auto&[c,v]:s){Cf d=c;d.o=-d.o;if(d.t0!=99)d.t0=-d.t0;for(auto&e:d.op)e.S=-e.S;put(n,d,v);}return n;}
string ser(const St&s){string r;auto p=[&](int x){r+=char(x+100);};for(auto&[c,v]:s){p(v);p(c.mode);p(c.o);p(c.has);p(c.t0==99?27:c.t0);p(c.l);p(c.op.size());for(auto&e:c.op){p(e.S);p(e.cs);p(e.M);p(e.lo);p(e.hi);p(e.val);}}return r;}
// canonical frame: cur=0 (e), x=2 (n), third free. pool of axis states
unordered_map<string,int> pool;vector<St> PS;vector<int> FL;
int id(const St&s){string k=ser(s);auto it=pool.find(k);if(it!=pool.end())return it->second;int i=PS.size();pool[k]=i;PS.push_back(s);FL.push_back(-1);return i;}
int fl(int i){if(FL[i]<0){int j=id(flip(PS[i]));FL[i]=j;FL[j]=i;}return FL[i];}
int HH=6;
typedef array<int,4> Key; vector<vector<int>> HS; map<vector<int>,int> hid; int hi_(const vector<int>&h){auto it=hid.find(h);if(it!=hid.end())return it->second;int i=HS.size();hid[h]=i;HS.push_back(h);return i;}
struct H{size_t operator()(const Key&k)const{size_t h=0;for(int x:k)h=h*1000003ull+x+0x9e3779b9;return h;}};
// history: recent letters, oldest first, trimmed to what can still close a loop of length <= HH
vector<int> trim(vector<int> h){int n=h.size(),p[3]={0,0,0},keep=0;for(int l=1;l<=n;l++){int e=h[n-l];p[ax(e)]+=sg(e);int d=abs(p[0])+abs(p[1])+abs(p[2]);if(l+d<=HH)keep=l;}
 return vector<int>(h.end()-keep,h.end());}
bool closes(const vector<int>&h){int n=h.size(),p[3]={0,0,0};for(int l=1;l<=n;l++){int e=h[n-l];p[ax(e)]+=sg(e);if(!p[0]&&!p[1]&&!p[2])return true;}return false;}
int LASTU=0;
Key canon(int cur,int x,vector<int> h,array<int,3>s){Key best;bool f=1;int th=3-ax(cur)-ax(x);h=trim(h);
 for(int u=0;u<2;u++){int mp[6];mp[cur]=0;mp[cur^1]=1;mp[x]=2;mp[x^1]=3;mp[2*th+u]=4;mp[2*th+(u^1)]=5;Key k;vector<int>g;for(int e:h)g.push_back(mp[e]);k[0]=hi_(g);
  for(int A=0;A<3;A++){int A2=mp[2*A]/2;int a=2*((A+1)%3),b=2*((A+2)%3);bool fp=q(a,b,A)!=q(mp[a],mp[b],A2);k[1+A2]=fp?fl(s[A]):s[A];}
  if(f||k<best){best=k;f=0;LASTU=u;}}return best;}
int main(int c,char**v){if(getenv("SA"))SA=atoi(getenv("SA"));if(c>1)G=atoi(v[1]);if(c>2)K=atoi(v[2]);if(c>3)B=atoi(v[3]);if(c>4)LIM=atol(v[4]);if(c>5)HH=atoi(v[5]);
 unordered_map<Key,int,H> ix;vector<Key>Q;vector<int>eu,ev,ew;vector<char>el,eU;
 // start: letters n then e; axis states of a fresh path
 St h;h[Cf{0,0,0,99,0,{}}]=0; array<int,3>s; for(int A=0;A<3;A++){St z;if(A==1)z[Cf{1,0,0,99,3,{}}]=0;else z=h; s[A]=id(z);}
 // start edge is 'n' (2); then step to 'e'
 {array<int,3>r;for(int A=0;A<3;A++){St z=PS[s[A]];stepAxis(z,A,2,4,0);r[A]=id(z);}Key k=canon(0,2,{2,0},r);ix[k]=0;Q.push_back(k);}
 map<array<int,5>,pair<int,int>> dummy; unordered_map<long long,pair<int,int>> memo;
 for(size_t i=0;i<Q.size();i++){Key k=Q[i];
  for(int b=0;b<6;b++){if(b==1)continue;vector<int>nh=HS[k[0]];{int m=nh.size();if(m>=2&&nh[m-1]!=nh[m-2]&&(nh[m-2]^1)==b)continue;}nh.push_back(b);if(closes(nh))continue; array<int,3>r;int w=0;
   for(int A=0;A<3;A++){long long mk=(long long)k[1+A]*18+A*6+b;auto it=memo.find(mk);if(it==memo.end()){St z=PS[k[1+A]];int g=stepAxis(z,A,0,2,b);it=memo.emplace(mk,make_pair(id(z),g)).first;}r[A]=it->second.first;w+=it->second.second;}
   Key n=b==0?canon(0,2,nh,r):canon(b,0,nh,r);int us=LASTU;auto it=ix.find(n);int j;if(it==ix.end()){j=Q.size();ix[n]=j;Q.push_back(n);}else j=it->second;
   eu.push_back(i);ev.push_back(j);ew.push_back(w);el.push_back("ewnsud"[b]);eU.push_back(us);}
  if(Q.size()>LIM){printf("G=%d K=%d B=%d: too many states (%zu, axis states %zu, done %zu)\n",G,K,B,Q.size(),PS.size(),i);return 0;}}
 printf("G=%d K=%d B=%d joint states %zu axis states %zu steps %zu\n",G,K,B,Q.size(),PS.size(),eu.size());fflush(stdout);
 if(getenv("DUMP")){auto show=[&](const St&z){for(auto&[c,v]:z){printf("     cost %d mode %d o %d has %d t0 %d l %d ops",v,c.mode,c.o,c.has,c.t0,c.l);for(auto&e:c.op)printf(" [S%d cs%d M%d %d..%d v%d]",e.S,e.cs,e.M,e.lo,e.hi,e.val);puts("");}};
  int sh=0;for(size_t e=0;e<eu.size();e++)if(eu[e]==ev[e]&&ew[e]>G&&sh++<2){Key k=Q[eu[e]];printf("loop state %d letter %c w %d flag %d\n",eu[e],el[e],ew[e],k[0]);for(int A=0;A<3;A++){printf("   axis %d id %d\n",A,k[1+A]);show(PS[k[1+A]]);}}
  // concrete path from start
  vector<int>pr(Q.size(),-1);for(size_t e=0;e<eu.size();e++)if(ev[e]&&pr[ev[e]]<0&&eu[e]<ev[e])pr[ev[e]]=e;
  return 0;}
 // positive cycle test for mean > P/D in units; slope 4 is mean G
 auto test=[&](long P,long D){vector<long>d(Q.size(),0);vector<int>par(Q.size(),-1);for(int it=0;it<3000;it++){bool ch=0;for(size_t e=0;e<eu.size();e++){long y=d[eu[e]]+ew[e]*D-P;if(y>d[ev[e]]){d[ev[e]]=y;par[ev[e]]=e;ch=1;}}
    if(!ch){long mx=0;for(size_t e=0;e<eu.size();e++)assert(d[ev[e]]>=d[eu[e]]+ew[e]*D-P);for(long y:d)mx=max(mx,y);printf("  mean <= %ld/%ld CERTIFIED (potential max %ld) => price <= %.4f L\n",P,D,mx,P/(4.0*G*D));return true;}
    if(it%20==19){vector<int>seen(Q.size(),0);for(size_t s0=0;s0<Q.size();s0++){int x=s0;while(x>=0&&!seen[x]&&par[x]>=0){seen[x]=s0+1;x=eu[par[x]];}if(par[x]>=0&&seen[x]==(int)s0+1){vector<int>ce;string z;int y=x;long W=0;int n=0;do{z+=el[par[y]];ce.push_back(par[y]);W+=ew[par[y]];n++;y=eu[par[y]];}while(y!=x);
      if(getenv("UF")){reverse(ce.begin(),ce.end());int M[6]={0,1,2,3,4,5};string o;for(int rep=0;rep<6;rep++){for(int e:ce){int b=string("ewnsud").find(el[e]);o+="ewnsud"[M[b]];int cur=b,xx=b==0?2:0,th=3-ax(cur)-ax(xx),u=eU[e];int mp[6];mp[cur]=0;mp[cur^1]=1;mp[xx]=2;mp[xx^1]=3;mp[2*th+u]=4;mp[2*th+(u^1)]=5;int N[6];for(int q=0;q<6;q++)N[mp[q]]=M[q];copy(N,N+6,M);}o+=' ';}printf("  unfolded: %s\n",o.c_str());}
      if(getenv("VB"))printf("  cycle mean %.4f (price %.4f) length %d\n",W/(double)n,W/(4.0*G*n),n);return false;}}}
   }printf("  undecided\n");return false;};
 if(!test(G,1)){for(int num=G*60+1;num<=G*120;num++)if(test(num,60))break;}
}
