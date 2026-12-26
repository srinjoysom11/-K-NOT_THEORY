// Search on a torus for strands with G = T + F' + C/6 - E/3 > 0. F' = real cost of all chains (formula of the Lean model).
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
int N[3],n;int VX[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
vector<array<int,6>>nb;vector<u8>m; // m[v]: bit d if edge in direction d used
int id(int x,int y,int z){return ((x%N[0]+N[0])%N[0]*N[1]+(y%N[1]+N[1])%N[1])*N[2]+(z%N[2]+N[2])%N[2];}
struct R{double G,T,F;int C,E,bad;};
int ANGQ(int x,int y){static const int t[3][3]={{5,4,3},{6,-1,2},{7,0,1}};return t[(x>0)-(x<0)+1][(y>0)-(y<0)+1];}
vector<int>seq,dr,cs; // vertices with outgoing direction ; component starts
vector<u8>USED;bool MARK=0; // bit 2*A+side at the lowest vertex of a cell: a chain that costs passes on that side (0 above, 1 below)
R eval(){R r{0,0,0,0,0,0};static vector<u8>seen;seen.assign(n,0);seq.clear();dr.clear();cs.clear();
 for(int s=0;s<n;s++)if(m[s]&&!seen[s]){cs.push_back(seq.size());int v=s,d=__builtin_ctz(m[s]);do{seen[v]=1;seq.push_back(v);dr.push_back(d);v=nb[v][d];int o=m[v]&~(1<<(d^1));d=__builtin_ctz(o);}while(v!=s);}
 cs.push_back(seq.size());r.E=seq.size();if(MARK)USED.assign(n,0);
 static vector<int>pos;pos.assign(n,-1);
 for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;int W[3]={0,0,0};for(int i=0;i<L;i++)for(int q=0;q<3;q++)W[q]+=VX[dr[a+i]][q];if(!W[0]&&!W[1]&&!W[2])r.bad+=2;for(int i=0;i<L;i++){int d0=dr[a+i],d1=dr[a+(i+1)%L],d2=dr[a+(i+2)%L];if(d0!=d1)r.C++;if(d2==(d0^1))r.bad++;
   int d3=dr[a+(i+3)%L],d4=dr[a+(i+4)%L];if((d0>>1)!=(d1>>1)&&(d1>>1)!=(d2>>1)&&(d0>>1)!=(d2>>1)&&d3==(d0^1)&&d4==(d1^1))r.bad++;
   int p[3]={0,0,0},lo[3]={0,0,0},hi[3]={0,0,0};for(int k=1;k<=11&&k<=2*L;k++){int d=dr[a+(i+k-1)%L];for(int q=0;q<3;q++){p[q]+=VX[d][q];lo[q]=min(lo[q],p[q]);hi[q]=max(hi[q],p[q]);}int w=(hi[0]-lo[0]<=1)+(hi[1]-lo[1]<=1)+(hi[2]-lo[2]<=1);if(w<2)break;if(k>=3&&abs(p[0])+abs(p[1])+abs(p[2])==1){r.bad++;break;}}}}
 struct Ce{int in,out,l,del,lo,hi,vlo,vhi,nx,pv;};static vector<Ce>ce;static vector<int>at;
 for(int A=0;A<3;A++){int up=2*A,B1=(A+1)%3,B2=(A+2)%3;ce.clear();at.assign(n,-1);
  for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;int h=-1;for(int i=0;i<L;i++)if(dr[a+i]>>1!=A){h=i;break;}if(h<0)continue;
   int first=ce.size();int i=h;do{int j=(i+1)%L,l=0,del=0;int v0=seq[a+j];while(dr[a+j]>>1==A){del+=dr[a+j]==up?1:-1;l++;j=(j+1)%L;}
     Ce x;x.in=dr[a+i];x.out=dr[a+j];x.l=l;x.del=del;int v1=seq[a+j];x.vlo=del>=0?v0:v1;x.vhi=del>=0?v1:v0;int q=ce.size();x.nx=q+1;x.pv=q-1;ce.push_back(x);
     int v=x.vlo;for(int k=0;k<=l;k++){at[v]=q;v=nb[v][up];}i=j;}while(i!=h);
   ce.back().nx=first;ce[first].pv=ce.size()-1;}
  auto qd=[&](int p,int h){int x=VX[p][B1]+VX[h][B1],y=VX[p][B2]+VX[h][B2];return ANGQ(x,y);};
  int K=ce.size();
  for(int c=0;c<K;c++){auto&x=ce[c];auto&y=ce[x.nx];if(x.l>1||y.l>1)continue;int a=qd(x.in,x.out),b=qd(y.in,y.out),t=abs(a-b);t=min(t,8-t);r.T+=max(0,t-x.l-y.l)/4.;}
  auto above=[&](int c){auto&x=ce[c];if(x.l>1)return -1;int d=at[nb[x.vhi][up]];if(d<0||ce[d].l+x.l>1)return -1;return d;};
  // chains: start cells where the strands enter by different sides
  for(int c=0;c<K;c++){int d=above(c);if(d<0||d==c)continue;for(int e=0;e<2;e++){
    auto fi=[&](int q){return e?ce[q].in:(ce[q].out^1);};auto fo=[&](int q){return e?ce[q].out:(ce[q].in^1);};
    if(ce[c].in==fi(d)||ce[c].out!=fo(d))continue; int s=c,t=d;vector<pair<int,int>>pth;int zs=0,zt=0;bool okk[2][4];memset(okk,1,sizeof okk);
    // levels: entry level of s = 0, of t: lowest t = highest s + 1
    {int sl=max(0,ce[s].del);int td=e?ce[t].del:-ce[t].del;zt=sl+1-min(0,td);}
    bool full=0;int guard=0;while(guard++<200){if(MARK)pth.push_back({ce[s].vlo,ce[t].vlo});int sd=ce[s].del,td=e?ce[t].del:-ce[t].del;int Ms=2*zs+sd,Mt=2*zt+td,qs=qd(ce[s].in,ce[s].out)%4,qt=qd(fi(t),fo(t))%4;
      for(int g=0;g<2;g++)for(int k=0;k<4;k++){int si=g?-1:1;int hs=Ms+k+(((si*qs-Ms-k)%4)+4)%4,ht=Mt+k+(((si*qt-Mt-k)%4)+4)%4;if(ht>hs)okk[g][k]=0;}
      if(ce[s].out!=fo(t)){full=1;break;}
      zs+=sd;zt+=td;s=ce[s].nx;t=e?ce[t].nx:ce[t].pv;if(above(s)!=t)break;}
    if(full){double z=0;for(int g=0;g<2;g++)for(int k=0;k<4;k++)z+=okk[g][k]/4.;r.F+=z;if(MARK&&z>0)for(auto&q:pth){USED[q.first]|=1<<(2*A);USED[q.second]|=1<<(2*A+1);}}
  }}}
 r.G=r.T+r.F+r.C/6.-r.E/3.;return r;}
void setup(int a,int b,int c){N[0]=a;N[1]=b;N[2]=c;n=a*b*c;nb.resize(n);m.assign(n,0);for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++)for(int d=0;d<6;d++)nb[id(x,y,z)][d]=id(x+VX[d][0],y+VX[d][1],z+VX[d][2]);}
void walk(int x,int y,int z,string w,int len){int v=id(x,y,z);string L="ewnsud";for(int i=0;i<len;i++){int d=L.find(w[i%w.size()]);m[v]^=1<<d;v=nb[v][d];m[v]^=1<<(d^1);}}

// Hybrid: in each view every turning cell with run<=1 is cut (one diagonal piece) or sharp (two pieces). Cost T+F of a view for given choices, and descent.
struct Ce2{int in,out,l,del,vlo,vhi,nx,pv;bool turn;};
struct View{vector<Ce2>ce;vector<int>at;int A,B1,B2;struct Ch{bool sf=0,ef=0;vector<array<int,3>>c;/*s,t,(zs,zt packed)*/vector<int>zs,zt;int e;};vector<Ch>ch;vector<u8>u;vector<vector<int>>inc;};
int qdir2(const View&V,int p,int h){int x=VX[p][V.B1]+VX[h][V.B1],y=VX[p][V.B2]+VX[h][V.B2];return ANGQ(x,y);}
void build(View&V,int A){auto&ce=V.ce;auto&at=V.at;V.A=A;V.B1=(A+1)%3;V.B2=(A+2)%3;int up=2*A;ce.clear();at.assign(n,-1);V.ch.clear();
  for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a,h=-1;for(int i=0;i<L;i++)if(dr[a+i]>>1!=A){h=i;break;}if(h<0)continue;int first=ce.size(),i=h;
   do{int j=(i+1)%L,l=0,del=0,v0=seq[a+j];while(dr[a+j]>>1==A){del+=dr[a+j]==up?1:-1;l++;j=(j+1)%L;}Ce2 x;x.in=dr[a+i];x.out=dr[a+j];x.l=l;x.del=del;int v1=seq[a+j];x.vlo=del>=0?v0:v1;x.vhi=del>=0?v1:v0;int q=ce.size();x.nx=q+1;x.pv=q-1;x.turn=(x.in>>1!=x.out>>1);ce.push_back(x);int v=x.vlo;for(int k=0;k<=l;k++){at[v]=q;v=nb[v][up];}i=j;}while(i!=h);
   ce.back().nx=first;ce[first].pv=ce.size()-1;}
  int K=ce.size();V.u.assign(K,0);V.inc.assign(K,{});
  auto above=[&](int c){auto&x=ce[c];if(x.l>1)return -1;int d=at[nb[x.vhi][up]];if(d<0||ce[d].l+x.l>1)return -1;return d;};
  for(int c=0;c<K;c++){int d=above(c);if(d<0||d==c)continue;for(int e=0;e<2;e++){auto fi=[&](int q){return e?ce[q].in:(ce[q].out^1);};auto fo=[&](int q){return e?ce[q].out:(ce[q].in^1);};
    bool cin=ce[c].in==fi(d),cout_=ce[c].out==fo(d);if(!cin&&!cout_)continue;if(cin&&above(ce[c].pv)==(e?ce[d].pv:ce[d].nx))continue;View::Ch H;H.e=e;H.sf=cin;int s=c,t=d,zs=0,zt;{int sl=max(0,ce[s].del),td=e?ce[t].del:-ce[t].del;zt=sl+1-min(0,td);}bool full=0;int guard=0;
    while(guard++<200){H.c.push_back({s,t,0});H.zs.push_back(zs);H.zt.push_back(zt);if(ce[s].out!=fo(t)){full=1;break;}zs+=ce[s].del;zt+=e?ce[t].del:-ce[t].del;s=ce[s].nx;t=e?ce[t].nx:ce[t].pv;if(above(s)!=t)break;}H.ef=!full;
    if(guard<200){int k=V.ch.size();V.ch.push_back(H);for(auto&q:H.c){V.inc[q[0]].push_back(k);V.inc[q[1]].push_back(k);}}}}}
// pieces of a cell: (direction, twice the level relative to entry), travel direction e
int segs(const View&V,int c,int e,int z,int*q,int*M){auto&x=V.ce[c];int p=e?x.in:(x.out^1),h=e?x.out:(x.in^1),d=e?x.del:-x.del;if(x.turn&&V.u[c]){q[0]=qdir2(V,p,p)%4;M[0]=2*z;q[1]=qdir2(V,h,h)%4;M[1]=2*(z+d);return 2;}q[0]=qdir2(V,p,h)%4;M[0]=2*z+d;return 1;}
int tv(const View&V,int p,int h){int c=VX[p][V.B1]*VX[h][V.B2]-VX[p][V.B2]*VX[h][V.B1];return c;} // 1 left, -1 right, 0 straight
bool wr(int g,int k,int qs,int Ms,int qt,int Mt){int si=g?-1:1,hs=Ms+k+(((si*qs-Ms-k)%4)+4)%4,ht=Mt+k+(((si*qt-Mt-k)%4)+4)%4;return ht<=hs;}
// State at a common side: s is left of t (in the direction of travel of s). For each phase k: least number of wrong crossings, both structures together.
double LAM=getenv("LAM")?atof(getenv("LAM")):1;
double chain(const View&V,const View::Ch&H){double r=0;int N_=H.c.size();for(int k=0;k<4;k++){double D[2]={0,0};if(!H.sf)D[0]=D[1]=0;
  for(int i=0;i<N_;i++){int c=H.c[i][0],d=H.c[i][1];int qs[2],Ms[2],qt[2],Mt[2];int a=segs(V,c,1,H.zs[i],qs,Ms),b=segs(V,d,H.e,H.zt[i],qt,Mt);auto&x=V.ce[c];auto&y=V.ce[d];int ps=x.in,hs=x.out,pt=H.e?y.in:(y.out^1),ht=H.e?y.out:(y.in^1);int us=tv(V,ps,hs),ut=tv(V,pt,ht);
   auto w=[&](int p,int q){return wr(0,k,qs[p],Ms[p],qt[q],Mt[q])+wr(1,k,qs[p],Ms[p],qt[q],Mt[q]);};
   bool ci=ps==pt,co=hs==ht;bool dS=us&&a==1,dT=ut&&b==1; // cut diagonals
   if(ci&&co){double E[2];
     if(a==1&&b==1){double x1=w(0,0);for(int o=0;o<2;o++)E[o]=min(D[o],D[!o]+x1);}
     else if(a==2&&b==2){E[0]=E[1]=min(D[0],D[1]);}
     else{ // one sharp, one cut: the sharp one is outside at the site
       int outer=(us>0)?(a==2?0:1):(a==2?1:0); // state in which the sharp strand is outside
       double w0=a==2?w(0,0):w(0,0),w1=a==2?w(1,0):w(0,1);
       for(int o=0;o<2;o++)E[o]=min(D[outer],D[!outer]+w0)+(o==outer?0:w1);}
     D[0]=E[0];D[1]=E[1];
     // a second, voluntary swap inside the cell is never needed
   }else{int need=us>ut;double cost; // cells where the strands separate
     int p=ci?0:a-1,q=ci?0:b-1; // half piece at the common side
     if(!dS&&!dT)cost=(a==2||b==2)?0:w(0,0); else cost=w(p,q);
     if(ci){double e=min(D[need],D[!need]+cost);D[0]=D[1]=e;}
     else{D[need]=0;D[!need]=cost;}}
  }r+=min(D[0],D[1])/4.;}return LAM*r;}
// excess of joints: inside a sharp cell, and from cell c to the next one
double inside_(const View&V,int c){auto&x=V.ce[c];if(!(x.turn&&V.u[c]))return 0;return max(0,2-2*x.l)/4.;}
double joint(const View&V,int c){auto&x=V.ce[c];auto&y=V.ce[x.nx];if(x.l>1&&y.l>1)return 0;auto end=[&](const Ce2&z,int i,bool last,int&run){if(z.l>1||(z.turn&&V.u[i])){run=0;int s=last?z.out:z.in;return qdir2(V,s,s);}run=z.l;return qdir2(V,z.in,z.out);};
  int r1,r2,a=end(x,c,1,r1),b=end(y,x.nx,0,r2);if(x.l>1||y.l>1)return 0;/* as in the present rule */int t=abs(a-b);t=min(t,8-t);return max(0,t-r1-r2)/4.;}
double total(const View&V){double r=0;for(size_t c=0;c<V.ce.size();c++)r+=inside_(V,c)+joint(V,c);for(auto&h:V.ch)r+=chain(V,h);return r;}
double locald(View&V,const vector<int>&S){ // cost of everything that touches the cells S
 double r=0;set<int>j,h;for(int c:S){r+=inside_(V,c);j.insert(c);j.insert(V.ce[c].pv);for(int k:V.inc[c])h.insert(k);}for(int c:j)r+=joint(V,c);for(int k:h)r+=chain(V,V.ch[k]);return r;}
double descend(View&V){for(bool go=1;go;){go=0;for(size_t c=0;c<V.ce.size();c++){vector<int>S={(int)c};for(int len=1;len<=3;len++){bool can=0;for(int x:S)can|=V.ce[x].turn&&V.ce[x].l<=1;if(can){double a=locald(V,S);for(int x:S)if(V.ce[x].turn&&V.ce[x].l<=1)V.u[x]^=1;double b=locald(V,S);if(b<a-1e-9)go=1;else for(int x:S)if(V.ce[x].turn&&V.ce[x].l<=1)V.u[x]^=1;}int z=V.ce[S.back()].nx;if(find(S.begin(),S.end(),z)!=S.end())break;S.push_back(z);}}}return total(V);}
double hybrid(double*cut=0,double*sharp=0){double r=0;View V;if(cut)*cut=0;if(sharp)*sharp=0;for(int A=0;A<3;A++){build(V,A);double b=1e9;for(int s=0;s<2;s++){for(size_t c=0;c<V.ce.size();c++)V.u[c]=s&&V.ce[c].turn&&V.ce[c].l<=1;double q=total(V);if(s==0&&cut)*cut+=q;if(s&&sharp)*sharp+=q;b=min(b,descend(V));}r+=b;}return r;}

#ifndef LIB
int main(int ac,char**av){int a=atoi(av[1]),b=atoi(av[2]),c=atoi(av[3]);setup(a,b,c);for(int i=4;i+1<ac;i+=2){int s=atoi(av[i]);walk(s/(b*c),s/c%b,s%c,av[i+1],strlen(av[i+1]));}
 R r=eval();double x,y,h=hybrid(&x,&y);printf("E %d C %d bad %d  old T+F %.3f = all cut %.3f | all sharp %.3f (<= C/2=%.1f) | hybrid %.3f | allowed L/4 = %.3f  %s\n",r.E,r.C,r.bad,r.T+r.F,x,y,r.C/2.,h,r.E/4.,h<=r.E/4.+1e-9?"ok":"TOO MUCH");}
#endif
