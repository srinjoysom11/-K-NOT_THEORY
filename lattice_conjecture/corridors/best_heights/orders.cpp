// hk: near-window heights + consistent sideways orders by annealing. stdin: packings; args: delta phases moves seed. Output: cost/(3L/4) and cost per view.
// Same model as best_heights.py; orders come from real positions, so they are consistent. Several reversals in a row are allowed.
#include <bits/stdc++.h>
using namespace std;typedef vector<int> VI;
struct Cell{int sx,sy,fi,fo,zi,zo,a;bool rev;};struct Jt{int i,j,q,base;VI rv;};struct Pr{int i,j,m,ns;int f[2],ei[2],qi[2],ej[2],qj[2],s[2];bool free_;signed char tab[4];};
static const int V[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};static int fl(int a,int b){return a>=0?a/b:-((-a+b-1)/b);}
struct Rng{uint64_t s;uint64_t n(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}double u(){return (n()>>11)*0x1p-53;}int i(int k){return n()%k;}}g;
struct View{vector<Cell>c;vector<Jt>J;vector<Pr>P;int nz,vert=0,ne=0,ng=0,nf=0;VI eg,eo,ef,gf;vector<VI>cJ,cP,gP,fP,eP,gR,gE;struct Rv{int cell,l,ql,h,qh;bool exitlow;int s,j;};vector<Rv>R;map<array<int,4>,int>E;
 int edge(int x,int y,int f,int z){array<int,4>k{x,y,f,((z%nz)+nz)%nz};auto it=E.find(k);if(it!=E.end())return it->second;int e=ne++;E[k]=e;return e;}};
int N[3];int FIX=0;
void fk(const View&v,const Cell&c,int f,int A,int&x,int&y,int&ax,int&s){int n1=N[(A+1)%3],n2=N[(A+2)%3];x=c.sx;y=c.sy;s=1;if(f==2)x=(x+n1-1)%n1,s=-1;if(f==3)y=(y+n2-1)%n2,s=-1;ax=f%2;}
bool build(View&v,const vector<pair<array<int,3>,string>>&S,int A,int ZM){int b1=(A+1)%3,b2=(A+2)%3;v.nz=N[A];int nz=v.nz;string L="ewnsud";auto face=[&](int d){int x=V[d][b1],y=V[d][b2];return x>0?0:y>0?1:x<0?2:3;};
 for(auto&st:S){auto&w=st.second;int l=w.size();vector<array<int,3>>p(l+1);p[0]=st.first;VI d(l);for(int i=0;i<l;i++){d[i]=L.find(w[i]);for(int k=0;k<3;k++)p[i+1][k]=p[i][k]+V[d[i]][k];}array<int,3>W;for(int k=0;k<3;k++)W[k]=p[l][k]-p[0][k];
  VI h;for(int i=0;i<l;i++)if(d[i]/2!=A)h.push_back(i);if(h.empty()){v.vert+=abs(W[A])/nz;continue;}int first=v.c.size(),m=h.size();
  for(int a=0;a<m;a++){int i=h[a],j=h[(a+1)%m];bool wr=a+1==m;Cell c;auto q=p[i+1];c.sx=((q[b1]%N[b1])+N[b1])%N[b1];c.sy=((q[b2]%N[b2])+N[b2])%N[b2];c.zi=q[A];c.zo=p[j][A]+(wr?W[A]:0);c.fi=(face(d[i])+2)%4;c.fo=face(d[j]);c.rev=c.fi==c.fo;static const int X[4]={1,0,-1,0},Y[4]={0,1,0,-1};int dx=X[c.fo]-X[c.fi],dy=Y[c.fo]-Y[c.fi];c.a=c.rev?0:(int)((lround(atan2(dy,dx)/(M_PI/4))+8)%8);v.c.push_back(c);}
  VI id;for(int k=first;k<(int)v.c.size();k++)if(!v.c[k].rev)id.push_back(k);
  if(id.empty()){v.vert+=abs(W[A])/nz;continue;}
  for(size_t a=0;a<id.size();a++){Jt J;J.i=id[a];J.j=id[(a+1)%id.size()];J.q=a+1==id.size()?W[A]/nz:0;for(int k=first+(J.i-first+1)%m;k!=J.j;k=first+(k-first+1)%m)J.rv.push_back(k);int n=J.rv.size(),D=((v.c[J.j].a-v.c[J.i].a-4*n)%8+12)%8-4;if(D==-4&&!n)return false;J.base=D;v.J.push_back(J);}}
 // edges and reversal groups
 int nc=v.c.size();struct EE{int e,q,s;};auto ed=[&](const Cell&c,int f,int z){int x,y,ax,s;fk(v,c,f,A,x,y,ax,s);return EE{v.edge(x,y,ax,z),fl(z,nz),s};};
 for(auto&c:v.c){ed(c,c.fo,c.zo);ed(c,c.fi,c.zi);}
 VI loop;VI par(v.ne),off(v.ne,0);iota(par.begin(),par.end(),0);function<int(int)>fd=[&](int x){if(par[x]==x)return x;int r=fd(par[x]);off[x]+=off[par[x]];par[x]=r;return r;};
 VI cj(nc,-1);for(size_t j=0;j<v.J.size();j++)for(int k:v.J[j].rv)cj[k]=j;
 for(int k=0;k<nc;k++)if(v.c[k].rev){auto&c=v.c[k];EE a=ed(c,c.fi,c.zi),b=ed(c,c.fo,c.zo);int ra=fd(a.e),rb=fd(b.e);if(ra!=rb){par[rb]=ra;off[rb]=off[a.e]+a.q-b.q-off[b.e];}else if(off[a.e]+a.q!=off[b.e]+b.q)loop.push_back(a.e); // a vertical line: all its copies keep together, so no large tilt at this face
   View::Rv r;r.cell=k;r.j=cj[k];r.s=a.s;bool lowin=c.zi<c.zo;r.l=lowin?a.e:b.e;r.ql=lowin?a.q:b.q;r.h=lowin?b.e:a.e;r.qh=lowin?b.q:a.q;r.exitlow=!lowin;v.R.push_back(r);}
 v.eg.resize(v.ne);v.eo.resize(v.ne);map<int,int>G;map<array<int,3>,int>F;v.ef.resize(v.ne);for(auto&k:v.E){array<int,3>f{k.first[0],k.first[1],k.first[2]};auto t=F.emplace(f,(int)F.size()).first;v.ef[k.second]=t->second;}v.nf=F.size();v.gf.assign(v.nf,0);for(int e:loop)v.gf[v.ef[e]]=1;
 for(int e=0;e<v.ne;e++){int r=fd(e);auto t=G.emplace(r,(int)G.size()).first;v.eg[e]=t->second;v.eo[e]=off[e];}v.ng=G.size();v.gE.assign(v.ng,{});for(int e=0;e<v.ne;e++)v.gE[v.eg[e]].push_back(e);
 map<pair<int,int>,VI>by;for(int i=0;i<nc;i++)if(!v.c[i].rev)by[{v.c[i].sx,v.c[i].sy}].push_back(i);
 for(auto&B:by)for(int i:B.second)for(int j:B.second){auto&a=v.c[i];auto&b=v.c[j];int hi=max(a.zi,a.zo),lj=min(b.zi,b.zo);for(int m=fl(hi-lj,nz)-1;;m++){int dd=lj+m*nz-hi;if(dd<=0)continue;if(dd>ZM)break;Pr p;p.i=i;p.j=j;p.m=m;p.ns=0;int fs[2]={a.fi,a.fo},zs[2]={a.zi,a.zo},ft[2]={b.fi,b.fo},zt[2]={b.zi+m*nz,b.zo+m*nz};for(int x=0;x<2;x++)for(int y=0;y<2;y++)if(fs[x]==ft[y]){EE e=ed(a,fs[x],zs[x]),q=ed(b,ft[y],zt[y]);int n=p.ns++;p.f[n]=x;p.ei[n]=e.e;p.qi[n]=e.q;p.ej[n]=q.e;p.qj[n]=q.q;p.s[n]=e.s;}
   bool any=0;for(int bits=0;bits<1<<p.ns;bits++){double ps[2]={(double)fs[0],(double)fs[1]};int ccw0=0;for(int n=0;n<p.ns;n++){int o=(bits>>n&1)?1:-1;if(!n)ccw0=o;ps[p.f[n]]+=.1*o;}double lo=min(ps[0],ps[1]),h2=max(ps[0],ps[1]);int c=0;for(int y=0;y<2;y++)c+=lo<ft[y]&&ft[y]<h2;p.tab[bits]=c==1?(p.ns==2?(ccw0>0?1:2):3):0;any|=c==1;}
   if(any){v.P.push_back(p);}}}
 v.cJ.assign(nc,{});v.cP.assign(nc,{});v.gP.assign(v.ng,{});v.fP.assign(v.nf,{});v.gR.assign(v.ng,{});for(size_t j=0;j<v.J.size();j++){v.cJ[v.J[j].i].push_back(j);if(v.J[j].j!=v.J[j].i)v.cJ[v.J[j].j].push_back(j);}
 for(size_t q=0;q<v.P.size();q++){auto&p=v.P[q];v.cP[p.i].push_back(q);if(p.j!=p.i)v.cP[p.j].push_back(q);set<int>gs,fs;for(int n=0;n<p.ns;n++){gs.insert(v.eg[p.ei[n]]);gs.insert(v.eg[p.ej[n]]);fs.insert(v.ef[p.ei[n]]);}for(int x:gs)v.gP[x].push_back(q);for(int x:fs)v.fP[x].push_back(q);}
 for(size_t r=0;r<v.R.size();r++)v.gR[v.eg[v.R[r].l]].push_back(r);return true;}
struct State{View&v;int S,sg;VI k,lo,hi;vector<double>p,u;vector<double>t;VI sense;
 double pos(int e,int q){return p[v.eg[e]]+u[e]+t[v.ef[e]]*(q+v.eo[e]);}
 double jc(int j){auto&J=v.J[j];int T=J.base;for(int r:J.rv)T+=4*sense[r];return .5*fabs(k[J.j]-k[J.i]+S*J.q+sg*(v.c[J.j].a-v.c[J.i].a)/4.-sg*T/4.);}
 double pc(int q){auto&P=v.P[q];if(FIX==8){double w=0;int d4=4*(k[P.j]-k[P.i]+S*P.m)+sg*(v.c[P.j].a-v.c[P.i].a);for(int x=0;x<1<<P.ns;x++){int c=P.tab[x];if(!c)continue;int need=c==3?1:((c==1)==(sg==1))?4:0;double z=c==3?(d4>0?0:(-d4)/4+1):(d4>=need?0:(need-d4+3)/4);w=max(w,z);}return w;}int b=0;for(int n=0;n<P.ns;n++)if((pos(P.ei[n],P.qi[n])>pos(P.ej[n],P.qj[n]))==(P.s[n]==1))b|=1<<n;int c=P.tab[b];if(!c)return 0;int d4=4*(k[P.j]-k[P.i]+S*P.m)+sg*(v.c[P.j].a-v.c[P.i].a);if(c==3)return d4>0?0:(-d4)/4+1;int need=((c==1)==(sg==1))?4:0;return d4>=need?0:(need-d4+3)/4;}
 int sen(int r){auto&R=v.R[r];bool la=pos(R.l,R.ql)>pos(R.h,R.qh);bool ea=(la==R.exitlow);return ea==(R.s==1)?-1:1;}
 double tot(){double x=.5*S*v.vert;for(size_t j=0;j<v.J.size();j++)x+=jc(j);for(size_t q=0;q<v.P.size();q++)x+=pc(q);return x;}};

// orders for given heights. stdin: moves seed A Z PH ; packing line ; PH lines with heights of all cells for + then - . out: J / P terms
int main(){long mv;int sd,A,Z,PH;while(cin>>mv>>sd>>A>>Z>>PH){string l;getline(cin,l);getline(cin,l);g.s=88172645463325252ull+sd*7919;stringstream ss(l);vector<pair<array<int,3>,string>>S;int s;string w;ss>>N[0]>>N[1]>>N[2];while(ss>>s>>w)S.push_back({{s/(N[1]*N[2]),s/N[2]%N[1],s%N[2]},w});
 View v;bool ok=build(v,S,A,9);int nc=v.c.size();if(!ok){puts("BAD");for(int p=0;p<PH;p++)for(int i=0;i<2*nc;i++)cin>>s;puts("END");fflush(stdout);continue;}
 printf("N %d %d\n",nc,v.vert);for(auto&c:v.c)printf("%d ",c.rev);puts("");
 for(int ph=0;ph<PH;ph++){State a[2]={{v,Z,1,{},{},{},{},{},{},{}},{v,Z,-1,{},{},{},{},{},{},{}}};for(auto&st:a){st.k.resize(nc);for(auto&x:st.k)cin>>x;st.p.resize(v.ng);for(auto&x:st.p)x=g.u()*10;st.u.resize(v.ne);for(auto&x:st.u)x=1e-3*g.u();st.t.resize(v.nf);for(auto&x:st.t)x=g.i(2)?.01:-.01;st.sense.assign(nc,1);}
  if(!v.ne)continue;a[1].u=a[0].u;a[1].p=a[0].p;a[1].t=a[0].t;for(auto&st:a)for(size_t r=0;r<v.R.size();r++)st.sense[v.R[r].cell]=st.sen(r);
  auto pen=[&]{int r=0;for(auto&R:v.R)r+=a[0].sense[R.cell]!=a[1].sense[R.cell];return r;};double cur=a[0].tot()+a[1].tot(),best=1e9;int pn=pen();State b0=a[0],b1=a[1];
  for(long it=0;it<mv;it++){double T=.5*pow(.04,it/(double)mv);State&st=a[g.i(2)];double d=0;
   if(g.u()<.8||v.R.empty()){bool tf=g.i(10)==0;int G=tf?g.i(v.nf):g.i(v.ng);const VI&pp=tf?v.fP[G]:v.gP[G];double old;for(int q:pp)d-=st.pc(q);if(tf){old=st.t[G];static const double tv[4]={.01,-.01,20,-20};st.t[G]=tv[g.i(v.gf[G]?2:4)];}else{old=st.p[G];st.p[G]=g.u()*10;}for(int q:pp)d+=st.pc(q);bool chg=0;if(tf)for(size_t r=0;r<v.R.size();r++)if(v.ef[v.R[r].l]==G&&st.sen(r)!=st.sense[v.R[r].cell]){chg=1;break;}
    if(!chg&&(d<=0||g.u()<exp(-d/T)))cur+=d;else(tf?st.t[G]:st.p[G])=old;}
   else{int r=g.i(v.R.size());int e=g.i(2)?v.R[r].l:v.R[r].h;bool both=g.i(4)!=0;double nu=1e-3*g.u();State*sp[2]={&st,both?(&st==a?a+1:a):0};double ou[2];VI os[2];int G=v.eg[e];set<int>jq;for(int x:v.gR[G])if(v.R[x].j>=0)jq.insert(v.R[x].j);
    for(int z=0;z<2;z++)if(sp[z]){auto&w=*sp[z];for(int j:jq)d-=w.jc(j);for(int q:v.gP[G])d-=w.pc(q);ou[z]=w.u[e];w.u[e]=nu;for(int x:v.gR[G]){os[z].push_back(w.sense[v.R[x].cell]);w.sense[v.R[x].cell]=w.sen(x);}for(int j:jq)d+=w.jc(j);for(int q:v.gP[G])d+=w.pc(q);}
    int n2=pen();double d2=d+3*(n2-pn);if(d2<=0||g.u()<exp(-d2/T)){cur+=d;pn=n2;}else for(int z=0;z<2;z++)if(sp[z]){auto&w=*sp[z];w.u[e]=ou[z];int y=0;for(int x:v.gR[G])w.sense[v.R[x].cell]=os[z][y++];}}
   if(!pn&&cur<best-1e-9){best=cur;b0.p=a[0].p;b0.u=a[0].u;b0.t=a[0].t;b0.sense=a[0].sense;b1.p=a[1].p;b1.u=a[1].u;b1.t=a[1].t;b1.sense=a[1].sense;}}
  State*B[2]={&b0,&b1};for(int z=0;z<2;z++){State&x=*B[z];for(size_t j=0;j<v.J.size();j++){auto&J=v.J[j];int T=J.base;for(int r:J.rv)T+=4*x.sense[r];int n=x.sg*(v.c[J.j].a-v.c[J.i].a-T);printf("J %d %d %d %d %d %d\n",ph,z,J.i,J.j,J.q,n/4);}
   for(size_t q=0;q<v.P.size();q++){auto&P=v.P[q];int bb=0;for(int n=0;n<P.ns;n++)if((x.pos(P.ei[n],P.qi[n])>x.pos(P.ej[n],P.qj[n]))==(P.s[n]==1))bb|=1<<n;int c=P.tab[bb];if(!c)continue;int da=x.sg*(v.c[P.j].a-v.c[P.i].a),K=c==3?fl(-da,4)+1:(((c==1)==(x.sg==1)?4:0)-da)/4;printf("P %d %d %d %d %d %d\n",ph,z,P.i,P.j,P.m,K);}}}
 puts("END");fflush(stdout);}}
