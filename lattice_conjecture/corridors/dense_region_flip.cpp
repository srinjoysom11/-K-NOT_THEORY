// Search on a torus for strands with G = T + F' + C/6 - E/3 > 0. F' = real cost of all chains (formula of the Lean model).
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8;
int N[3],n;int VX[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
vector<array<int,6>>nb;vector<u8>m; // m[v]: bit d if edge in direction d used
int id(int x,int y,int z){return ((x%N[0]+N[0])%N[0]*N[1]+(y%N[1]+N[1])%N[1])*N[2]+(z%N[2]+N[2])%N[2];}
struct R{double G,T,F;int C,E,bad,fl=0;};int FL=1;
int ANGQ(int x,int y){static const int t[3][3]={{5,4,3},{6,-1,2},{7,0,1}};return t[(x>0)-(x<0)+1][(y>0)-(y<0)+1];}
vector<int>seq,dr,cs; // vertices with outgoing direction ; component starts
R eval(){R r{0,0,0,0,0,0};static vector<u8>seen;seen.assign(n,0);seq.clear();dr.clear();cs.clear();
 for(int s=0;s<n;s++)if(m[s]&&!seen[s]){cs.push_back(seq.size());int v=s,d=__builtin_ctz(m[s]);do{seen[v]=1;seq.push_back(v);dr.push_back(d);v=nb[v][d];int o=m[v]&~(1<<(d^1));d=__builtin_ctz(o);}while(v!=s);}
 cs.push_back(seq.size());r.E=seq.size();
 static vector<int>pos;pos.assign(n,-1);
 for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;int W[3]={0,0,0};for(int i=0;i<L;i++)for(int q=0;q<3;q++)W[q]+=VX[dr[a+i]][q];if(!W[0]&&!W[1]&&!W[2])r.bad+=2;for(int i=0;i<L;i++){int d0=dr[a+i],d1=dr[a+(i+1)%L],d2=dr[a+(i+2)%L];if(d0!=d1)r.C++;if(d2==(d0^1))r.bad++;
   int d3=dr[a+(i+3)%L],d4=dr[a+(i+4)%L];if((d0>>1)!=(d1>>1)&&(d1>>1)!=(d2>>1)&&(d0>>1)!=(d2>>1)&&d3==(d0^1)&&d4==(d1^1))r.bad++;
   int p[3]={0,0,0},lo[3]={0,0,0},hi[3]={0,0,0};for(int k=1;k<=11&&k<=2*L;k++){int d=dr[a+(i+k-1)%L];for(int q=0;q<3;q++){p[q]+=VX[d][q];lo[q]=min(lo[q],p[q]);hi[q]=max(hi[q],p[q]);}int w=(hi[0]-lo[0]<=1)+(hi[1]-lo[1]<=1)+(hi[2]-lo[2]<=1);if(w<2)break;if(k>=3&&abs(p[0])+abs(p[1])+abs(p[2])==1){r.bad++;break;}}}}
 if(!r.bad&&r.G==0&&FL)for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;for(int i=0;i<L;i++){int d0=dr[a+i],d1=dr[a+(i+1)%L];if(d0>>1==d1>>1||m[nb[seq[a+i]][d1]])continue;
   int w[18];for(int k=0;k<18;k++)w[k]=dr[a+((i-8+k)%L+L)%L];swap(w[8],w[9]);bool b=0;
   for(int s=0;s<16&&!b;s++){int p[3]={0,0,0},lo[3]={0,0,0},hi[3]={0,0,0};if(w[s+2>17?17:s+2]==(w[s]^1)&&s+2<18){b=1;break;}
     if(s+4<18&&w[s]>>1!=w[s+1]>>1&&w[s+1]>>1!=w[s+2]>>1&&w[s]>>1!=w[s+2]>>1&&w[s+3]==(w[s]^1)&&w[s+4]==(w[s+1]^1)){b=1;break;}
     for(int k=0;s+k<18;k++){int d=w[s+k];for(int q=0;q<3;q++){p[q]+=VX[d][q];lo[q]=min(lo[q],p[q]);hi[q]=max(hi[q],p[q]);}int wd=(hi[0]-lo[0]<=1)+(hi[1]-lo[1]<=1)+(hi[2]-lo[2]<=1);if(wd<2)break;if(k>=2&&abs(p[0])+abs(p[1])+abs(p[2])==1){b=1;break;}}}
   r.fl+=b;}}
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
    if(ce[c].in==fi(d)||ce[c].out!=fo(d))continue; int s=c,t=d;int zs=0,zt=0;bool okk[2][4];memset(okk,1,sizeof okk);
    // levels: entry level of s = 0, of t: lowest t = highest s + 1
    {int sl=max(0,ce[s].del);int td=e?ce[t].del:-ce[t].del;zt=sl+1-min(0,td);}
    bool full=0;int guard=0;while(guard++<200){int sd=ce[s].del,td=e?ce[t].del:-ce[t].del;int Ms=2*zs+sd,Mt=2*zt+td,qs=qd(ce[s].in,ce[s].out)%4,qt=qd(fi(t),fo(t))%4;
      for(int g=0;g<2;g++)for(int k=0;k<4;k++){int si=g?-1:1;int hs=Ms+k+(((si*qs-Ms-k)%4)+4)%4,ht=Mt+k+(((si*qt-Mt-k)%4)+4)%4;if(ht>hs)okk[g][k]=0;}
      if(ce[s].out!=fo(t)){full=1;break;}
      zs+=sd;zt+=td;s=ce[s].nx;t=e?ce[t].nx:ce[t].pv;if(above(s)!=t)break;}
    if(full)for(int g=0;g<2;g++)for(int k=0;k<4;k++)r.F+=okk[g][k]/4.;
  }}}
 r.G=min((r.E/2.+r.T+r.F)/3.,(r.E+r.C)/6.)-r.E/4.;return r;}
void setup(int a,int b,int c){N[0]=a;N[1]=b;N[2]=c;n=a*b*c;nb.resize(n);m.assign(n,0);for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++)for(int d=0;d<6;d++)nb[id(x,y,z)][d]=id(x+VX[d][0],y+VX[d][1],z+VX[d][2]);}
void walk(int x,int y,int z,string w,int len){int v=id(x,y,z);string L="ewnsud";for(int i=0;i<len;i++){int d=L.find(w[i%w.size()]);m[v]^=1<<d;v=nb[v][d];m[v]^=1<<(d^1);}}

// isotopy-preserving square moves (BFACF): 1 edge <-> 3 edges, corner flip; others only if the face is free
template<class RG> int shorten(RG&g,long steps,vector<u8>&best){auto U=[&]{return uniform_real_distribution<>(0,1)(g);};
 auto len=[&]{int c=0;for(int v=0;v<n;v++)c+=__builtin_popcount(m[v]);return c/2;};int E=len(),mn=E;best=m;
 for(long i=0;i<steps;i++){double f=double(i%200000)/200000,b=.2+2.2*f;int v=g()%n;if(!m[v])continue;int a=g()%6;if(!(m[v]>>a&1))continue;int c=g()%6;if(c>>1==a>>1)continue;
  int w=nb[v][a],v2=nb[v][c],w2=nb[w][c];int l=m[v]>>c&1,r=m[w]>>c&1,o=m[v2]>>a&1;int k=1+l+r+o,dE=4-2*k;
  if(k==4)continue;if(k==1&&(m[v2]||m[w2]))continue;if(k==2){if(o)continue;if(l&&m[w2])continue;if(r&&m[v2])continue;}
  if(dE>0&&U()>exp(-b*dE))continue;
  auto tg=[&](int x,int d){m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);};tg(v,a);tg(v,c);tg(w,c);tg(v2,a);E+=dE;if(E<mn){mn=E;best=m;}}
 return mn;}
int main(int ac,char**av){
 if(ac<3){ // test: known packings
  setup(8,8,3);walk(0,0,0,"eennuuss",8);R r=eval();
  setup(3,6,6);for(int j=0;j<3;j++)for(int k=0;k<3;k++)walk(0,2*j,2*k,"e",3);
  for(int k=0;k<3;k++)walk(2*k,0,2*k+1,"eenn",12);for(int j=0;j<3;j++)walk(2*j+1,2*j+1,0,"eeuu",12);bool ok=1;for(int v=0;v<n;v++)if(m[v]&&__builtin_popcount(m[v])!=2)ok=0;
  printf("known packing: degrees ok %d\n",ok);if(ok){r=eval();printf("T %.3f F %.3f C %d E %d bad %d G %.4f (expected per 11 edges: T 2, F 1, C 4, G 0)\n",r.T,r.F,r.C,r.E,r.bad,r.G);}return 0;}
 int seed=atoi(av[1]);double secs=atof(av[2]);mt19937_64 g(seed);auto U=[&]{return uniform_real_distribution<>(0,1)(g);};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double best=-9,best2=-9;string bs2;long tot=0;int runs=0;string bs;
 while(el()<secs){int dm[3];for(int&d:dm)d=3+g()%4;for(int&d:dm)d=3+g()%3;if(dm[0]*dm[1]*dm[2]>64)dm[g()%3]=3;bool sd=runs%5==4;if(sd){dm[0]=3*(1+g()%2);dm[1]=dm[2]=6;}setup(dm[0],dm[1],dm[2]);if(sd){for(int j=0;j<3;j++)for(int k=0;k<3;k++)walk(0,2*j,2*k,"e",dm[0]);for(int o=0;o<dm[0];o+=3){for(int k=0;k<3;k++)walk(2*k+o,0,2*k+1,"eenn",12);for(int j=0;j<3;j++)walk(2*j+1+o,2*j+1,0,"eeuu",12);}for(int v=0;v<n;v++)if(m[v]&&__builtin_popcount(m[v])!=2){puts("seed state broken");return 1;}}runs++;vector<u8>keep;long rej=0;double rb=-9;R kr;kr.G=0;kr.E=1;double mu=.05*U();R cur=eval();double t1=el(),dur=min(secs-t1,6+6*U());
  auto sc=[&](const R&r,double pen){return r.G+mu*r.E-pen*(r.bad+.7*r.fl);};vector<pair<int,u8>>undo;
  for(;;){double f=(el()-t1)/dur;if(f>=1)break;double T=(sd?.25:.6)*pow(.04,f),pen=.15+1.2*f;
   for(int it=0;it<200;it++){tot++;undo.clear();auto tog=[&](int v,int d){int w=nb[v][d];undo.push_back({v,m[v]});m[v]^=1<<d;undo.push_back({w,m[w]});m[w]^=1<<(d^1);};
    int v=g()%n,a=g()%3,b=(a+1+g()%2)%3;double u=U();if(u<.03){int w=v;for(int i=0;i<N[a];i++){int x=nb[w][2*a];tog(w,2*a);w=x;}}
    else{int h=1+(u<.3)+(u<.1),v1=v;vector<pair<int,int>>e;/* rectangle 1 x h */int w=v;for(int i=0;i<h;i++){e.push_back({w,2*a});w=nb[w][2*a];}e.push_back({w,2*b});w=nb[w][2*b];for(int i=0;i<h;i++){w=nb[w][2*a+1];e.push_back({w,2*a});}w=v1;e.push_back({w,2*b});for(auto&q:e)tog(q.first,q.second);}
    bool ok=1;for(auto&q:undo){int c=__builtin_popcount(m[q.first]);if(c!=0&&c!=2){ok=0;break;}}
    R nw=cur;if(ok){nw=eval();ok=U()<exp((sc(nw,pen)-sc(cur,pen))/T);}
    if(ok){cur=nw;if(cur.bad==0&&cur.fl==0&&cur.E>0){double q=cur.G/cur.E;if(q>1e-6&&q>kr.G/kr.E){auto sv=m;vector<u8>b;int mn=shorten(g,200000,b);if(mn<cur.E)mn=mn;m=sv;if(mn<cur.E){rej++;q=-9;}else{kr=cur;keep=m;}}if(q>rb)rb=q;if(!sd&&q>best2+1e-9){best2=q;char b[200];sprintf(b,"torus %dx%dx%d E %d C %d T %.2f F %.2f G/E %.4f",N[0],N[1],N[2],cur.E,cur.C,cur.T,cur.F,q);bs2=b;}if(q>best+1e-9){best=q;char b[300];sprintf(b,"torus %dx%dx%d E %d C %d T %.2f F %.2f G %.4f G/E %.4f",N[0],N[1],N[2],cur.E,cur.C,cur.T,cur.F,cur.G,q);bs=b;if(cur.G>1e-6){string o;for(size_t c=0;c+1<cs.size();c++){char p[60];sprintf(p," [%d]",seq[cs[c]]);o+=p;for(int i=cs[c];i<cs[c+1];i++)o+="ewnsud"[dr[i]];}bs+=o;}}}}
    else for(int i=undo.size();i--;)m[undo[i].first]=undo[i].second;}}
 if(!keep.empty()){m=keep;vector<u8>b;int mn=shorten(g,4000000,b);m=b;R z=eval();printf("%s torus %dx%dx%d violator E %d C %d G %.2f -> shortest found %d (C %d T %.2f F %.2f G %.2f, bad %d)\n",sd?"seeded":"empty ",N[0],N[1],N[2],kr.E,kr.C,kr.G,mn,z.C,z.T,z.F,z.G,z.bad);fflush(stdout);}
 else printf("%s torus %dx%dx%d none; best G/E %.4f, shortenable violators %ld\n",sd?"seeded":"empty ",N[0],N[1],N[2],rb,rej);}
 printf("seed %d runs %d moves %ld best: %s\n     from empty: %s\n",seed,runs,tot,bs.c_str(),bs2.c_str());}
