// separation of chains. All words in view letters: 0..3 planar travel directions (ccw), 4 up, 5 down.
// stdin commands: "H n" then n lines: word q sg value (height offset of the centre cell, r=1 context) ; "P n": word side d value ; "S D KC limit eps" -> violated chains
// output per chain: viol ; word a, word b (with contexts); index of first cell ; levels ; options (cell index per g,q)
#include <bits/stdc++.h>
using namespace std;typedef string W;int K,R;
static const int VX[6]={1,0,-1,0,0,0},VY[6]={0,1,0,-1,0,0},VZ[6]={0,0,0,0,1,-1};
int inv(int c){return c<4?(c+2)%4:9-c;}
unordered_map<W,char> okm;
bool last_ok(const W&w){ // is the last letter allowed after the others (at most 9 before)
 int n=w.size();if(n<2)return true;int c=w[n-1];if(w[n-2]==inv(c))return false;int run=0;for(int i=n-1;i>=0&&w[i]==c;i--)run++;if(run>K)return false;
 if(c<4){for(int i=n-2;i>=0;i--)if(w[i]<4){if((w[i]-c)%4==2||(w[i]-c)%4==-2)return false;break;}}
 // also reversals in the other two views: letters of the same axis opposite with only letters orthogonal.. view along x: planar letters are y,z
 for(int ax=0;ax<2;ax++){auto pl=[&](int d){return ax==0?(VX[d]==0):(VY[d]==0);};if(!pl(c))continue;for(int i=n-2;i>=0;i--)if(pl(w[i])){if(w[i]==inv(c))return false;break;}}
 int p[3]={0,0,0},lo[3]={0,0,0},hi[3]={0,0,0};int m=0;for(int i=n-1;i>=0&&m<10;i--){m++;p[0]-=VX[(int)w[i]];p[1]-=VY[(int)w[i]];p[2]-=VZ[(int)w[i]];for(int k=0;k<3;k++)lo[k]=min(lo[k],p[k]),hi[k]=max(hi[k],p[k]);int s=abs(p[0])+abs(p[1])+abs(p[2]);if(!s)return false;if(m>=3&&s==1){int e[3]={hi[0]-lo[0],hi[1]-lo[1],hi[2]-lo[2]};sort(e,e+3);if(e[1]<=1)return false;}}
 return true;}
bool okw(const W&w){auto it=okm.find(w);if(it!=okm.end())return it->second;bool r=true;for(size_t i=1;i<w.size()&&r;i++)r=last_ok(w.substr(i>9?i-9:0,min(i,(size_t)9)+1));okm[w]=r;return r;}
int ANG[4][4];int angf(int fi,int fo){return ANG[fi][fo];}
struct Cl{int a,b,z;};struct HV{double v[2][4];};unordered_map<W,HV> H;unordered_map<W,array<array<double,4>,2>> P;
W key(const W&pre,const W&mid,const W&post){W k=pre;k+=char(9);k+=mid;k+=char(9);k+=post;return k;}
unordered_map<W,pair<double,W>> PM[2][4];int D,KC;long nodes=0;
W cellw(const Cl&c){W m(1,char(c.a));m+=W(abs(c.z),char(c.z>0?4:5));m+=char(c.b);return m;}
pair<double,W>& pmin(const W&pre,const W&mid,const W&post,int s,int d){auto&M=PM[s][d];W k=key(pre,mid,post);auto it=M.find(k);if(it!=M.end())return it->second;vector<W>L{pre+mid+post};for(int i=pre.size();i<R;i++){vector<W>N;for(auto&w:L)for(int c=0;c<6;c++){W x=W(1,char(c))+w;if(okw(x))N.push_back(x);}L=N;}for(int i=post.size();i<R;i++){vector<W>N;for(auto&w:L)for(int c=0;c<6;c++){W x=w+char(c);if(okw(x))N.push_back(x);}L=N;}
 pair<double,W>b{1e9,W()};for(auto&w:L){auto f=P.find(w);double y=f==P.end()?0:f->second[s][d];if(y<b.first)b={y,w};}return M[k]=b;}
int fl(int a,int b){return a>=0?a/b:-((-a+b-1)/b);}
// base window height
void base(int a,int B,int sg,int&k0,int&q){int v=B-sg*a;q=((v%4)+4)%4;double y=q/4.+.125,b=v/4.+.125;k0=(int)lround(b+(y<.5?-y:1-y));}
struct Str{W w;vector<Cl>c;vector<array<int,2>>p;vector<int>z;}; // p: positions of entry and exit letters; z levels before each cell
double DLT=0;
double hv(const Str&s,int i,int B,int g){const Cl&c=s.c[i];int a=angf((c.a+2)%4,c.b),k0,q;base(a,B,g?-1:1,k0,q);W x=s.w.substr(s.p[i][0]-1,s.p[i][1]-s.p[i][0]+3);auto it=H.find(x);return k0+DLT*B+(it==H.end()?0:it->second.v[g][q]);}
bool xtype(const Cl&A,const Cl&B,int oi,int oo,int K0[2]){ // oi/oo: order sign at entry / exit face of A if shared, else 0
 int fs[2]={(A.a+2)%4,A.b},ft[2]={(B.a+2)%4,B.b};double ps[2]={(double)fs[0],(double)fs[1]};int first=0,n=0,o[2]={oi,oo};for(int x=0;x<2;x++)if(fs[x]==ft[0]||fs[x]==ft[1]){n++;ps[x]+=.1*o[x];if(!first)first=o[x];}double lo=min(ps[0],ps[1]),hi=max(ps[0],ps[1]);int c=0;for(int y=0;y<2;y++)c+=lo<ft[y]&&ft[y]<hi;if(c!=1)return false;int da=angf(ft[0],ft[1])-angf(fs[0],fs[1]);for(int g=0;g<2;g++){int sg=g?-1:1;K0[g]=n==2?fl(((first>0)==(sg==1)?4:0)-sg*da,4):fl(-sg*da,4)+1;}return true;}
struct Out{double v;Str a,b;array<int,8>o;};vector<Out>out;double EPS;Str A,B;int side0;
unordered_map<W,array<array<double,8>,2>> UP;vector<Str>UW;struct Cst{array<double,8>c;array<int,8>o;};
bool option(int i,int oi,int oo,Cst&C){int K0[2];if(!xtype(A.c[i],B.c[i],oi,oo,K0))return false;int za=2*A.z[i]+A.c[i].z,zb=2*B.z[i]+B.c[i].z;for(int g=0;g<2;g++)for(int q=0;q<4;q++){double d=max(0.,K0[g]+hv(A,i,q+za,g)-hv(B,i,q+zb,g));if(d<C.c[4*g+q]-1e-12)C.c[4*g+q]=d,C.o[4*g+q]=i;}return true;}
int gapof(int i){int za=A.z[i],zb=B.z[i];return min(zb,zb+B.c[i].z)-max(za,za+A.c[i].z);}
double paid(){double t=0;for(size_t i=0;i<A.c.size();i++){int d=gapof(i);if(d>D)continue;for(int s=0;s<2;s++){Str&S=s?B:A;int p=S.p[i][0],q=S.p[i][1];int l=min(p,R);t+=pmin(S.w.substr(p-l,l),S.w.substr(p,q-p+1),S.w.substr(q+1,R),s,d).first;}}return t;}
double sum(const Cst&C){double s=0;for(double x:C.c)s+=x;return s/4;}
void push(Str&S,const Cl&c,W&save){save=S.w;int p=S.w.size()-1;S.w+=W(abs(c.z),char(c.z>0?4:5));S.w+=char(c.b);S.c.push_back(c);S.p.push_back({p,(int)S.w.size()-1});S.z.push_back(S.z.back()+S.c[S.c.size()-2].z);}
void pop(Str&S,const W&save){S.w=save;S.c.pop_back();S.p.pop_back();S.z.pop_back();}
int turn(const Cl&c){int t=(c.b-c.a+4)%4;return t==3?-1:t;}
void emit(double v,const Cst&C){Out o;o.v=v;o.a=A;o.b=B;o.o=C.o;out.push_back(o);}
void finish(Cst C,int n){ // last cell has different exits; choose next letters
 int e=turn(A.c[n])>turn(B.c[n])?1:-1;if(n&&e==side0)return;if(!n&&0)return;
 for(int x=0;x<6;x++){A.w+=char(x);if(okw(A.w)){for(int y=0;y<6;y++){B.w+=char(y);if(okw(B.w)){Cst E=C;option(n,-side0,0,E);double t=sum(E);if(t>EPS){t-=paid();if(t>EPS)emit(t,E);}}B.w.pop_back();}}A.w.pop_back();}}
void rec(const Cst&C,int n){nodes++;int last=n-1; // cells 0..n-1 fixed, all with shared exit; the last one waits for its next letter
 for(int za=-K;za<=K;za++)for(int ta=-1;ta<2;ta++){Cl a{A.c[last].b,(A.c[last].b+ta+4)%4,za};W sa;push(A,a,sa);if(okw(A.w))for(int zb=-K;zb<=K;zb++)for(int tb=-1;tb<2;tb++){Cl b{B.c[last].b,(B.c[last].b+tb+4)%4,zb};W sb;push(B,b,sb);if(okw(B.w)&&gapof(n)==1){Cst E=C;option(last,last?-side0:0,last?-side0:-side0,E);
    // option at an inner cell: entry order -side0, exit order after crossing is -side0 as well
    double t=sum(E);if(t>EPS&&t-paid()>EPS){if(a.b!=b.b)finish(E,n);else if(n+1>=KC)emit(t-paid(),E);else rec(E,n+1);}}pop(B,sb);}pop(A,sa);}}
int main(int c,char**v){K=atoi(v[1]);R=atoi(v[2]);for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b){int fx[4]={1,0,-1,0},fy[4]={0,1,0,-1};ANG[a][b]=((int)lround(atan2(fy[b]-fy[a],fx[b]-fx[a])/(M_PI/4))+8)%8;}
 string cmd;auto rd=[](const string&s){W w;for(char x:s)w+=char(x-'0');return w;};
 while(cin>>cmd){if(cmd=="H"){long n;cin>>n>>DLT;H.clear();while(n--){string s;int q,g;double x;cin>>s>>q>>g>>x;auto w=rd(s);auto it=H.find(w);if(it==H.end()){HV h;memset(&h,0,sizeof h);it=H.emplace(w,h).first;}it->second.v[g][q]=x;}}
  else if(cmd=="U"){long n;cin>>n;UP.clear();while(n--){string s;int sd,d;double x;cin>>s>>sd>>d>>x;auto w=rd(s);auto it=UP.find(w);if(it==UP.end()){array<array<double,8>,2>z{};it=UP.emplace(w,z).first;}it->second[sd][d]=x;}}
  else if(cmd=="V"){int g1;size_t lim;cin>>g1>>lim>>EPS;if(UW.empty())for(int a=0;a<4;a++)for(int z=-K;z<=K;z++)for(int tt=-1;tt<2;tt++)for(int p=0;p<6;p++)for(int e=0;e<6;e++){Cl c{a,(a+tt+4)%4,z};W w=W(1,char(p))+cellw(c)+char(e);if(okw(w)){Str S;S.w=w;S.c={c};S.p={{1,(int)w.size()-2}};S.z={0};UW.push_back(S);}}
   struct UO{double v;int a,b,d,o[8];};vector<UO>L;auto pay=[&](const W&w,int s,int d){auto it=UP.find(w);return it==UP.end()?0.:it->second[s][d];};
   for(size_t i=0;i<UW.size();i++)if(UW[i].c[0].a==0)for(size_t j=0;j<UW.size();j++)for(int d=2;d<=g1;d++){A=UW[i];B=UW[j];B.z[0]=d+max(0,A.c[0].z)+max(0,-B.c[0].z);double best[8]={0};UO o;o.a=i;o.b=j;o.d=d;fill(o.o,o.o+8,-1);bool any=false;
     for(int x=0;x<4;x++){int K0[2];if(!xtype(A.c[0],B.c[0],x&1?1:-1,x&2?1:-1,K0))continue;int za=A.c[0].z,zb=2*B.z[0]+B.c[0].z;for(int g=0;g<2;g++)for(int q=0;q<4;q++){double y=K0[g]+hv(A,0,q+za,g)-hv(B,0,q+zb,g);if(y>best[4*g+q]+1e-12)best[4*g+q]=y,o.o[4*g+q]=x,any=true;}}
     if(!any)continue;double v=0;for(double y:best)v+=y;v=v/4-pay(A.w,0,d)-pay(B.w,1,d);if(v>EPS){o.v=v;L.push_back(o);}}
   sort(L.begin(),L.end(),[](const UO&a,const UO&b){return a.v>b.v;});map<int,int>c1,c2;vector<UO*>keep;for(auto&o:L){if(c1[o.a]<6||c2[o.b]<6){c1[o.a]++;c2[o.b]++;keep.push_back(&o);}if(keep.size()>=lim)break;}
   printf("%zu %zu\n",L.size(),keep.size());auto sh=[](const W&w){string s;for(char x:w)s+=char('0'+x);return s;};for(auto*o:keep){printf("%.6f %s %s %d",o->v,sh(UW[o->a].w).c_str(),sh(UW[o->b].w).c_str(),o->d);for(int x:o->o)printf(" %d",x);puts("");}fflush(stdout);}
  else if(cmd=="P"){long n;cin>>n;P.clear();for(auto&x:PM)for(auto&y:x)y.clear();while(n--){string s;int sd,d;double x;cin>>s>>sd>>d>>x;auto w=rd(s);auto it=P.find(w);if(it==P.end()){array<array<double,4>,2>z{};it=P.emplace(w,z).first;}it->second[sd][d]=x;}}
  else{size_t lim;cin>>D>>KC>>lim>>EPS;out.clear();nodes=0;
   auto startstr=[&](Str&S,int pre,Cl c,int z){S.w=W(1,char(pre))+cellw(c);S.c={c};S.p={{1,(int)S.w.size()-1}};S.z={z};};
   for(int ta=-1;ta<2;ta++)for(int tb=-1;tb<2;tb++)for(int za=-K;za<=K;za++)for(int zb=-K;zb<=K;zb++)for(int pa=0;pa<6;pa++)for(int pb=0;pb<6;pb++)for(int gap=1;gap<=1;gap++){
     int zz=gap+max(0,za)+max(0,-zb);
     if(ta!=tb){Cl a{(4-ta)%4,0,za},b{(4-tb)%4,0,zb};startstr(A,pa,a,0);startstr(B,pb,b,zz);if(!okw(A.w)||!okw(B.w))continue;side0=ta<tb?-1:1;Cst C;C.c.fill(9);C.o.fill(-1);rec(C,1);}
     else if(ta==0){Cl a{0,0,za};for(int d=1;d<4;d+=2){Cl b{d,d,zb};startstr(A,pa,a,0);startstr(B,pb,b,zz);if(!okw(A.w)||!okw(B.w))continue;for(int x=0;x<6;x++){A.w+=char(x);if(okw(A.w))for(int y=0;y<6;y++){B.w+=char(y);if(okw(B.w)){Cst C;C.c.fill(9);C.o.fill(-1);option(0,0,0,C);double t=sum(C);if(t>EPS){t-=paid();if(t>EPS)emit(t,C);}}B.w.pop_back();}A.w.pop_back();}}}}
   sort(out.begin(),out.end(),[](const Out&a,const Out&b){return a.v>b.v;});size_t tot=out.size();map<vector<W>,int>use;vector<Out*>keep;
   for(auto&o:out){A=o.a;B=o.b;vector<W>k;for(size_t i=0;i<A.c.size();i++){int d=gapof(i);if(d>D)continue;for(int s=0;s<2;s++){Str&S=s?B:A;int p=S.p[i][0],q=S.p[i][1],l=min(p,R);k.push_back(pmin(S.w.substr(p-l,l),S.w.substr(p,q-p+1),S.w.substr(q+1,R),s,d).second+char(20+s*4+d));}}sort(k.begin(),k.end());if(use[k]++<2)keep.push_back(&o);if(keep.size()>=lim)break;}
   printf("%zu %zu %ld\n",tot,keep.size(),nodes);auto sh=[](const W&w){string s;for(char x:w)s+=char('0'+x);return s;};
   for(auto*o:keep){A=o->a;B=o->b;printf("%.6f %s %s %d %d",o->v,sh(A.w).c_str(),sh(B.w).c_str(),B.z[0],(int)A.c.size());for(int x:o->o)printf(" %d",x);
    int m=0;string t;for(size_t i=0;i<A.c.size();i++){int d=gapof(i);if(d>D)continue;for(int s=0;s<2;s++){Str&S=s?B:A;int p=S.p[i][0],q=S.p[i][1],l=min(p,R);t+=" "+sh(pmin(S.w.substr(p-l,l),S.w.substr(p,q-p+1),S.w.substr(q+1,R),s,d).second)+" "+to_string(s)+" "+to_string(d);m++;}}printf(" %d%s\n",m,t.c_str());}
   fflush(stdout);}}}
