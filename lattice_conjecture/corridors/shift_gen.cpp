// Rule tester with movable crossing points on faces. Rule: offset of a horizontal edge e: +t2 (prev straight) or +t1 (prev = single vertical) toward the side of a lateral next edge; reversed in time likewise.
// Output: strand signatures with their cell-class multisets, and pairs of signatures with positive least cost.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> W;
int VX[6]={1,-1,0,0,0,0},VY[6]={0,0,1,-1,0,0},VZ[6]={0,0,0,0,1,-1};
double t1_,t2_;
bool okw(const int*w,int n){ // path, no a b -a, box rule (ends at distance 1 in a 1x1xm box)
  int p[10][3]={{0}};for(int i=0;i<n;i++){p[i+1][0]=p[i][0]+VX[w[i]];p[i+1][1]=p[i][1]+VY[w[i]];p[i+1][2]=p[i][2]+VZ[w[i]];}
  for(int i=0;i+1<n;i++)if((w[i]^1)==w[i+1])return 0;for(int i=0;i+2<n;i++)if((w[i]^1)==w[i+2])return 0;
  for(int i=0;i<=n;i++)for(int j=i+3;j<=n;j++){int d=0;for(int k=0;k<3;k++)d+=abs(p[i][k]-p[j][k]);if(d==0)return 0;
    if(d==1&&(j-i)%2==1){int e[3];for(int k=0;k<3;k++){int a=99,b=-99;for(int q=i;q<=j;q++){a=min(a,p[q][k]);b=max(b,p[q][k]);}e[k]=b-a;}sort(e,e+3);if(e[1]<=1)return 0;}}
  return 1;}
bool okl(const W&w){int n=w.size();if(n<=7)return okw(w.data(),n);for(int i=0;i+7<=n;i++)if(!okw(w.data()+i,7))return 0;return 1;}
bool lat(int a,int b){return b<4&&(a>>1)!=(b>>1);}
// offset vector (x,y) of the crossing point of horizontal edge w[i]
void offs(const W&w,int i,double*o){o[0]=o[1]=0;int e=w[i],n=w.size();auto side=[&](int pv,int pv2,int nx)->double{ if(!lat(e,nx))return 0; if(pv==e)return t2_; if(pv>3&&pv2<4)return t1_; return 0;};
  int p=w[i-1],q=w[i+1];int p2=i>=2?w[i-2]:9,q2=i+2<n?w[i+2]:9;double a=side(p,p2,q),b=side(q,q2,p);
  if(q<4){o[0]+=a*VX[q];o[1]+=a*VY[q];} if(p<4){o[0]-=b*VX[p];o[1]-=b*VY[p];}}
string cls(const W&w,int i,int j,bool flip){string s;for(int k=i-1;k<=j+1;k++){int c=w[k];if(flip&&c>3)c^=1;s+=char('0'+c);}return s;}
struct Cell{int kind;int fin,fout;double pi[2],po[2];int lev2;}; // kind 0 H,1 T,2 free ; faces as edge dirs (in: dir of travel in, out)
struct Sig{vector<Cell>c;vector<int>L;bool operator<(const Sig&o)const{return key()<o.key();}string key()const{string s;char b[99];for(auto&x:c){sprintf(b,"%d%d%d%d,%.3f,%.3f,%.3f,%.3f;",x.kind,x.kind==2?0:x.fin,x.kind==2?0:x.fout,x.lev2,x.kind==2?0:x.pi[0],x.kind==2?0:x.pi[1],x.kind==2?0:x.po[0],x.kind==2?0:x.po[1]);s+=b;}for(int l:L){sprintf(b,"L%d",l);s+=b;}return s;}};
double PI=acos(-1);
typedef array<double,2>P2;
double cr(P2 a,P2 b,P2 c){return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);}
const double EP=1e-5;
// cost of a cell. order at in/out faces for shared faces: r = +1: s is moved left of t.
double ccost(const Cell&s,const Cell&t,int base,bool shin,bool shout,int oi,int oo){
  if(s.kind==2||t.kind==2)return 0;double g=(t.lev2+2*base-s.lev2)/2.;double len=1-g/2;if(len<=0)return 0;
  auto pt=[&](const Cell&c,bool in){int d=in?c.fin:c.fout;double q=in?-.5:.5;const double*o=in?c.pi:c.po;return P2{q*VX[d]+o[0],q*VY[d]+o[1]};};
  P2 a=pt(s,1),b=pt(s,0),c=pt(t,1),d=pt(t,0);
  if(shin&&oi){int f=s.fin;a[0]+=-VY[f]*EP*oi;a[1]+=VX[f]*EP*oi;} if(shout&&oo){int f=s.fout;b[0]+=-VY[f]*EP*oo;b[1]+=VX[f]*EP*oo;}
  if(cr(a,b,c)*cr(a,b,d)>=0||cr(c,d,a)*cr(c,d,b)>=0)return 0;
  double x=fabs(atan2(b[1]-a[1],b[0]-a[0])-atan2(d[1]-c[1],d[0]-c[0]))/PI;x=fmod(x,1.);x=min(x,1-x);double v=len-x;return v>1e-3?v:0;}
// wrong order for a fixed height offset c (levels doubled: kappa=lev2/4), structure sg
double wr(const Cell&s,const Cell&t,int base,bool shin,bool shout,int oi,int oo,double c0,int sg){
  if(s.kind==2||t.kind==2)return 0;double g=(t.lev2+2*base-s.lev2)/2.;if(g>=2)return 0;
  auto pt=[&](const Cell&c,bool in){int d=in?c.fin:c.fout;double q=in?-.5:.5;const double*o=in?c.pi:c.po;return P2{q*VX[d]+o[0],q*VY[d]+o[1]};};
  P2 a=pt(s,1),b=pt(s,0),c=pt(t,1),d=pt(t,0);
  if(shin&&oi){int f=s.fin;a[0]+=-VY[f]*EP*oi;a[1]+=VX[f]*EP*oi;} if(shout&&oo){int f=s.fout;b[0]+=-VY[f]*EP*oo;b[1]+=VX[f]*EP*oo;}
  if(cr(a,b,c)*cr(a,b,d)>=0||cr(c,d,a)*cr(c,d,b)>=0)return 0;
  double f=sg*atan2(b[1]-a[1],b[0]-a[0])/PI,h=sg*atan2(d[1]-c[1],d[0]-c[0])/PI,ks=c0+s.lev2/4.,kt=c0+(t.lev2+2*base)/4.;
  double hs=ks+(f-ks-floor(f-ks)),ht=kt+(h-kt-floor(h-kt));return ht<hs?1:0;}
int main(int ac,char**av){t1_=atof(av[1]);t2_=atof(av[2]);int NMAX=atoi(av[3]);
 map<string,int>cid;auto ci=[&](const string&s){return cid.emplace(s,cid.size()).first->second;};
 // strands: 4 letters before D1, D1..Dn with at most one vertical edge between, 4 letters after
 struct G{map<Sig,pair<int,set<vector<int>>>>m[2];};map<vector<int>,G>groups;int ns=0;vector<Sig>SG;vector<int>SS;vector<set<vector<int>>>SM;
 for(int n=1;n<=NMAX;n++){
  vector<W>cores;function<void(W,int)>rec=[&](W c,int k){if(k==n){cores.push_back(c);return;}for(int v=0;v<3;v++)for(int d=0;d<4;d++){W x=c;if(v)x.push_back(3+v);x.push_back(d);if(okl(x))rec(x,k+1);}};rec(W{0},1);
  for(auto&co:cores){vector<int>D;for(int c:co)if(c<4)D.push_back(c);
   vector<W>cx{co};for(int r=0;r<4;r++){vector<W>y;for(auto&w:cx)for(int c=0;c<6;c++){W x=w;x.push_back(c);int m=x.size(),q=min(m,7);if(okw(x.data()+m-q,q))y.push_back(x);}cx=y;}
   for(int r=0;r<4;r++){vector<W>y;for(auto&w:cx)for(int c=0;c<6;c++){W x{c};x.insert(x.end(),w.begin(),w.end());int q=min((int)x.size(),7);if(okw(x.data(),q))y.push_back(x);}cx=y;}
   int a=4,b=4+co.size()-1;
   for(auto&w:cx){Sig S;vector<pair<int,int>>cc; // cells as pairs of indices of horizontal edges
     int x0=w[3]<4?3:(w[2]<4?2:-1),x1=w[b+1]<4?b+1:(w[b+2]<4?b+2:-1);vector<int>hz;for(int i=a;i<=b;i++)if(w[i]<4)hz.push_back(i);
     int lev=0;vector<int>LV(w.size()+1,0); // level (doubled) at start of each edge, relative to D1
     for(int i=a+1;i<(int)w.size();i++)LV[i]=LV[i-1]+2*VZ[w[i-1]];for(int i=a-1;i>=0;i--)LV[i]=LV[i+1]-2*VZ[w[i]];
     auto mk=[&](int i,int j){Cell c;c.kind=j==i+1?0:1;c.fin=w[i];c.fout=w[j];offs(w,i,c.pi);offs(w,j,c.po);c.lev2=(LV[i]+LV[j])/2;return c;};
     Cell fr;fr.kind=2;fr.fin=fr.fout=0;fr.lev2=0;fr.pi[0]=fr.pi[1]=fr.po[0]=fr.po[1]=0;
     if(x0>=0){S.c.push_back(mk(x0,a));cc.push_back({x0,a});}else S.c.push_back(fr);
     for(size_t k=0;k+1<hz.size();k++){S.c.push_back(mk(hz[k],hz[k+1]));cc.push_back({hz[k],hz[k+1]});}
     if(x1>=0){S.c.push_back(mk(b,x1));cc.push_back({b,x1});}else S.c.push_back(fr);
     for(int h:hz)S.L.push_back(LV[h]); // face levels
     double o[2];// offsets at faces kept in cells ; for free ends the face offset matters: store in L
     offs(w,a,o);S.L.push_back((int)round(1000*(o[0]*-VY[w[a]]+o[1]*VX[w[a]])));offs(w,b,o);S.L.push_back((int)round(1000*(o[0]*-VY[w[b]]+o[1]*VX[w[b]])));
     for(int side=0;side<2;side++){vector<int>m;for(auto&p:cc)m.push_back(ci(cls(w,p.first,p.second,side)));sort(m.begin(),m.end());auto&g=groups[D].m[side];auto it=g.find(S);if(it==g.end()){it=g.emplace(S,make_pair(ns++,set<vector<int>>())).first;}it->second.second.insert(m);}
   }}}
 fprintf(stderr,"signatures %d\n",ns);
 // pairs
 long np=0;map<pair<int,int>,double>PR;
 for(auto&gg:groups){auto&A=gg.second.m[0];auto&B=gg.second.m[1];int n=gg.first.size();
  for(auto&s:A)for(auto&t:B)for(int base=1;base<=2;base++){const Sig&S=s.first,&T=t.first;bool ok=1;
    vector<double>so(n),to(n);
    for(int i=0;i<n&&ok;i++){int g=T.L[i]+2*base-S.L[i];if(g<2||g>4)ok=0;} if(!ok)continue;
    for(int i=0;i<=n&&ok;i++){const Cell&x=S.c[i],&y=T.c[i];bool fre=x.kind==2||y.kind==2;double g=9;if(!fre){g=(y.lev2+2*base-x.lev2)/2.;if(g<(x.kind+y.kind)*.5+1)ok=0;}
      bool end=(i==0||i==n);if(!end&&g>=2)ok=0;if(end&&!fre&&g<2){if(i==0&&x.fin==y.fin)ok=0;if(i==n&&x.fout==y.fout)ok=0;}}
    if(!ok)continue;
    auto lo=[&](const Sig&Q,int i){if(i==0)return Q.L[n]/1000.;if(i==n-1)return Q.L[n+1]/1000.;const Cell&c=Q.c[i+1];int f=c.fin;return c.pi[0]*-VY[f]+c.pi[1]*VX[f];};
    auto allowed=[&](int i,int o){double d=lo(S,i)-lo(T,i);if(fabs(d)<1e-4)return true;return (d>0)==(o==1);};
    auto dp=[&](function<double(int,int,int)>f){double best[2],nb[2];for(int o=0;o<2;o++)best[o]=allowed(0,o)?f(0,0,o?1:-1):1e9;
      for(int i=1;i<n;i++){nb[0]=nb[1]=1e9;for(int p=0;p<2;p++)if(allowed(i,p))for(int o=0;o<2;o++)if(best[o]<1e8)nb[p]=min(nb[p],best[o]+f(i,o?1:-1,p?1:-1));best[0]=nb[0];best[1]=nb[1];}
      double r=1e9;for(int o=0;o<2;o++)if(best[o]<1e8)r=min(r,best[o]+f(n,o?1:-1,0));return r;};
    double best[1]={dp([&](int i,int x,int y){return ccost(S.c[i],T.c[i],base,i>0,i<n,x,y);})};
    if(best[0]>1e-3){double q=0;const int N=96;for(int k=0;k<N;k++)for(int sg=-1;sg<=1;sg+=2)q+=dp([&](int i,int x,int y){return wr(S.c[i],T.c[i],base,i>0,i<n,x,y,(k+.5)/N*1.,sg);})/N;best[0]=min(best[0],q);}
    if(best[0]>1e-3){double&v=PR[{s.second.first,t.second.first}];v=max(v,best[0]);np++;}}}
 // single cells without common face: straight against straight
 // printed as pairs with synthetic signatures
 fprintf(stderr,"pairs with cost %ld\n",np);
 set<int>used;for(auto&p:PR){used.insert(p.first.first);used.insert(p.first.second);}
 for(auto&c:cid)printf("C %d %s\n",c.second,c.first.c_str());
 for(auto&gg:groups)for(int side=0;side<2;side++)for(auto&s:gg.second.m[side])if(used.count(s.second.first))for(auto&m:s.second.second){printf("S %d",s.second.first);for(int c:m)printf(" %d",c);puts("");}
 for(auto&p:PR)printf("P %d %d %.6f\n",p.first.first,p.first.second,p.second);
}
