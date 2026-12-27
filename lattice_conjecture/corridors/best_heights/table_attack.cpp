// nrev: search for packings WITHOUT reversals (no strand doubles back in any of the three views) whose cost with the plain window heights exceeds 3L/4.
//   ./nrev check < packings         cost/(3L/4) of given packings (same model as shared.py: real heights, best crossing cell for each pair, gaps up to 6)
//   ./nrev seed secs maxside [start file]   annealing on random tori; prints improvements
#include <bits/stdc++.h>
using namespace std;typedef vector<int> VI;typedef unsigned char u8;
static const int V[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};static const int FX[4]={1,0,-1,0},FY[4]={0,1,0,-1};
int N[3],n;vector<array<int,6>>nb;vector<u8>m;int AN[4][4];
struct Rng{uint64_t s;uint64_t r(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}double u(){return (r()>>11)*0x1p-53;}int i(int k){return r()%k;}}g;
inline int fl(int a,int b){return a>=0?a/b:-((-a+b-1)/b);}inline int md(int a,int b){a%=b;return a<0?a+b:a;}
int id(int x,int y,int z){return (md(x,N[0])*N[1]+md(y,N[1]))*N[2]+md(z,N[2]);}
static int SK[3]={0,0,0};static vector<int>RT[3],ZH[3];static int NZ[3];
void setup(int a,int b,int c){N[0]=a;N[1]=b;N[2]=c;n=a*b*c;nb.resize(n);m.assign(n,0);for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++)for(int d=0;d<6;d++){int X=x+V[d][0],Y=y+V[d][1],Z=z+V[d][2],k=fl(Z,c);Z-=k*c;Y-=k*SK[2];X-=k*SK[1];k=fl(Y,b);Y-=k*b;X-=k*SK[0];nb[id(x,y,z)][d]=id(X,Y,Z);}
 for(int A=0;A<3;A++){RT[A].assign(n,-1);ZH[A].assign(n,0);for(int v=0;v<n;v++)if(RT[A][v]<0){int x=v,k=0;do{RT[A][x]=v;ZH[A][x]=k++;x=nb[x][2*A];}while(x!=v);NZ[A]=k;}}}
struct Cell{int fi,fo,a,zi,zo,col,nx,mx,pv,mp,st,ie,oe;const double*of;const array<pair<int,int>,8>*va;};static map<tuple<string,int,int>,double>RU;static unordered_map<string,array<double,8>>OF;struct Con{int lo,up;double c;string k;int sg;};static vector<Con>CN;static vector<Cell>*CP;static bool REC=0;static int RC=getenv("RC")?atoi(getenv("RC")):1;static unordered_map<string,double>TB;static double AC[512];static int SM=getenv("STR")?1:0;
const int D=6;static const int KM=getenv("KMAX")?atoi(getenv("KMAX")):99; // longest straight run allowed
static const int SKEW=getenv("SKEW")?1:0;
static const int NOL=getenv("NOLINE")?1:0;
struct Res{double c;int E,bad,n3=0,arg=0;};
static const double BT=getenv("BETA")?atof(getenv("BETA")):0; // bonus for each straight run of 3 (use with KMAX=3)
VI sq,dr,cs;string dump(){string o;char b[90];if(SK[0]||SK[1]||SK[2])sprintf(b,"L %d %d %d %d %d %d",N[0],N[1],N[2],SK[0],SK[1],SK[2]);else sprintf(b,"%d %d %d",N[0],N[1],N[2]);o=b;for(size_t c=0;c+1<cs.size();c++){o+=" "+to_string(sq[cs[c]])+" ";for(int i=cs[c];i<cs[c+1];i++)o+="ewnsud"[dr[i]];}return o;}
static const int RVV[6]={2,3,0,1,5,4};static int PP[8][6];
static void collect(const Cell&c,int dir,int nc,int A,string&w){ // edges in travel direction, view letters
 int a=cs[c.st],L=cs[c.st+1]-a,b1=(A+1)%3,b2=(A+2)%3;auto let=[&](int i){int d=dr[a+md(i,L)];int x=V[d][b1],y=V[d][b2];int v=V[d][A]>0?4:V[d][A]<0?5:x>0?0:y>0?1:x<0?2:3;return dir>0?v:RVV[v];};
 int i=dir>0?c.ie:c.oe;w.clear();for(int k=RC;k>0;k--)w+=char('0'+let(i-dir*k));w+=char('0'+let(i));int h=0;while(h<nc){i+=dir;int v=let(i);w+=char('0'+v);h+=v<4;}for(int k=1;k<=RC;k++)w+=char('0'+let(i+dir*k));}
static string rev(const string&w){string o(w.rbegin(),w.rend());for(char&c:o)c='0'+RVV[c-'0'];return o;}
static void canon(const string&a,const string&b,int d1,int d2,bool single,string&key,int&sg){ // sg 1: lower share is the table value, -1: one minus it, 0: symmetric
 string best;int S=0;for(int r=0;r<(single?4:2);r++){string x=(single?r&1:r)?rev(a):a,y=(single?r>>1:r)?rev(b):b;int e1=(!single&&r)?d2:d1,e2=(!single&&r)?d1:d2;for(int f=0;f<2;f++)for(int p=0;p<8;p++){string u=x,v=y;for(string*z:{&u,&v})for(char&c:*z){int q=PP[p][c-'0'];if(f&&q>3)q=9-q;c='0'+q;}string k=f?v+"|"+u:u+"|"+v;k+="|"+to_string(e1)+(single?"":","+to_string(e2));int s=f?-1:1;if(best.empty()||k<best){best=k;S=s;}else if(k==best&&s!=S)S=0;}}key=best;sg=S;}
static const double*offs(const string&w){auto it=OF.find(w);if(it!=OF.end())return it->second.data();array<double,8>o;
 for(int g=0;g<2;g++)for(int q=0;q<4;q++){int sg=g?-1:1;map<tuple<string,int,int>,int>c;for(int p=0;p<8;p++)for(int f=0;f<2;f++){string x=w;for(char&z:x){int a=PP[p][z-'0'];if(f&&a>3)a=9-a;z='0'+a;}int rf=p>3;for(int r=0;r<2;r++){string y=r?rev(x):x;int G=((rf+f)&1)?-sg:sg;auto k=make_tuple(y,f?3-q:q,G);int S=f?-1:1;auto u=c.find(k);if(u==c.end())c[k]=S;else if(u->second!=S)u->second=0;}}
  auto m=*c.begin();double v=0;if(m.second){auto u=RU.find(m.first);if(u!=RU.end())v=m.second*u->second;}o[4*g+q]=v;}
 if(OF.size()>2000000){OF.clear();}return OF.emplace(w,o).first->second.data();}
static bool LP=0;static map<string,int>VI_;static double MM=1;static string LO;
static const array<pair<int,int>,8>&var8(const string&w){static unordered_map<string,array<pair<int,int>,8>>ME;auto it=ME.find(w);if(it!=ME.end())return it->second;array<pair<int,int>,8>o;
 for(int g=0;g<2;g++)for(int q=0;q<4;q++){int sg=g?-1:1;map<tuple<string,int,int>,int>c;for(int p=0;p<8;p++)for(int f=0;f<2;f++){string x=w;for(char&z:x){int a=PP[p][z-'0'];if(f&&a>3)a=9-a;z='0'+a;}int rf=p>3;for(int r=0;r<2;r++){string y=r?rev(x):x;int G=((rf+f)&1)?-sg:sg;auto k=make_tuple(y,f?3-q:q,G);int S=f?-1:1;auto u=c.find(k);if(u==c.end())c[k]=S;else if(u->second!=S)u->second=0;}}
  auto m=*c.begin();if(!m.second){o[4*g+q]={-1,0};continue;}string k=get<0>(m.first)+" "+to_string(get<1>(m.first))+" "+to_string(get<2>(m.first));auto u=VI_.find(k);int id;if(u==VI_.end()){id=VI_.size();VI_[k]=id;printf("V %d %s\n",id,k.c_str());}else id=u->second;o[4*g+q]={id,m.second};}
 return ME.emplace(w,o).first->second;}
static double share(int i,int j,int di,int dj,int nc,int d1,int d2,int A,double c);
Res eval(bool cost=true){Res r{0,0,0};static vector<u8>seen;seen.assign(n,0);sq.clear();dr.clear();cs.clear();
 for(int s=0;s<n;s++)if(m[s]&&!seen[s]){cs.push_back(sq.size());int v=s,d=__builtin_ctz(m[s]);do{seen[v]=1;sq.push_back(v);dr.push_back(d);v=nb[v][d];int o=m[v]&~(1<<(d^1));if(!o){r.bad=999;return r;}d=__builtin_ctz(o);}while(v!=s);}
 cs.push_back(sq.size());r.E=sq.size();if(!r.E){r.bad=999;return r;}
 if(NOL)for(size_t c=0;c+1<cs.size();c++){bool s=1;for(int i=cs[c];i<cs[c+1];i++)s&=dr[i]==dr[cs[c]];r.bad+=s;}
 for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;
  for(int A=0;A<3;A++){int first=-1,last=-1;for(int i=0;i<L;i++){int d=dr[a+i];if(d/2==A)continue;if(last>=0&&d==(last^1))r.bad++;if(first<0)first=d;last=d;}if(first>=0&&last==(first^1))r.bad++;}
  if(KM<99){int run=0;for(int i=0;i<2*L;i++){run=i&&dr[a+i%L]==dr[a+(i-1)%L]?run+1:1;if(run>KM){r.bad++;run=0;}}}
  for(int i=0;i<L;i++){int p[3]={0,0,0},lo[3]={0,0,0},hi[3]={0,0,0};for(int k=1;k<=11&&k<=2*L;k++){int d=dr[a+(i+k-1)%L];for(int q=0;q<3;q++){p[q]+=V[d][q];lo[q]=min(lo[q],p[q]);hi[q]=max(hi[q],p[q]);}int w=(hi[0]-lo[0]<=1)+(hi[1]-lo[1]<=1)+(hi[2]-lo[2]<=1);if(w<2)break;if(k>=3&&abs(p[0])+abs(p[1])+abs(p[2])==1){r.bad++;break;}}}}
 if(!cost||r.bad)return r;if(REC)CN.clear();
 if(cs.size()>500){r.bad=1;return r;}for(size_t c=0;c<cs.size();c++)AC[c]=0;double tj=0,tc=0;double line=0;static vector<Cell>C;CP=&C;static vector<VI>by;
 for(int A=0;A<3;A++){int nz=NZ[A],b1=(A+1)%3,b2=(A+2)%3;C.clear();by.resize(n);
  auto face=[&](int d){int x=V[d][b1],y=V[d][b2];return x>0?0:y>0?1:x<0?2:3;};
  static VI cols;for(int c:cols)by[c].clear();cols.clear();
  for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;static VI h,z;h.clear();z.assign(L+1,0);z[0]=0;
   for(int i=0;i<L;i++){int d=dr[a+i];if(d/2!=A)h.push_back(i);z[i+1]=z[i]+V[d][A];}int W=z[L]-z[0];if(h.empty()){line+=.5*L;AC[c]+=.5*L;continue;}int q=h.size(),base=C.size();
   for(int t=0;t<q;t++){int i=h[t],j=h[(t+1)%q];bool wr=t+1==q;Cell x;x.fi=(face(dr[a+i])+2)%4;x.fo=face(dr[a+j]);x.a=AN[x.fi][x.fo];int s=sq[a+(i+1)%L];x.zi=ZH[A][s];x.zo=x.zi+z[j]+(wr?W:0)-z[i+1];x.col=RT[A][s];x.st=c;x.ie=i;x.oe=j;if(!RU.empty()||LP){string y;auto let=[&](int u){int d=dr[a+md(u,L)];return char('0'+(d/2!=A?face(d):d%2?5:4));};int gp=md(j-i-1,L);if(q==1)gp=L-1;for(int u=-1;u<=gp+2;u++)y+=let(i+u);if(LP){x.va=&var8(y);x.of=nullptr;}else x.of=offs(y);}else x.of=nullptr;
    x.nx=base+(t+1)%q;x.pv=base+(t-1+q)%q;by[x.col].push_back(C.size());cols.push_back(x.col);C.push_back(x);}}
  int K=C.size();for(int i=0;i<K;i++){C[i].mx=C[i].zo-C[C[i].nx].zi;C[i].mp=C[i].zi-C[C[i].pv].zo;}
auto ht=[&](int i,int mm,int q,int sg)->double{int v=q+C[i].zi+C[i].zo+2*mm-sg*C[i].a;return fl(v+2,4)+(C[i].of?C[i].of[(sg<0?4:0)+md(v,4)]:0.);};
  for(int i=0;i<K;i++){int j=C[i].nx,mm=C[i].mx,da=C[j].a-C[i].a,T=md(da+4,8)-4;for(int sg=1;sg>=-1;sg-=2)for(int q=0;q<4;q++){double z=fabs(ht(j,mm,q,sg)-ht(i,0,q,sg)+sg*(da-T)/4);tj+=z;AC[C[i].st]+=z*.125;}}
  auto vr=[&](int i,int mm,int q,int sg){return (*C[i].va)[(sg<0?4:0)+md(q+C[i].zi+C[i].zo+2*mm-sg*C[i].a,4)];};
  if(LP)for(int i=0;i<K;i++){int j=C[i].nx,mm=C[i].mx,da=C[j].a-C[i].a,T=md(da+4,8)-4;for(int sg=1;sg>=-1;sg-=2)for(int q=0;q<4;q++){auto a=vr(i,0,q,sg),b=vr(j,mm,q,sg);printf("J %d %d %d %d %d %d\n",C[i].st,(int)lround(ht(j,mm,q,sg)-ht(i,0,q,sg)+sg*(da-T)/4),b.first,b.second,a.first,-a.second);}}
  auto lim=[&](int i,int j,int o0,int f0,int o1,int f1,int sg)->int{ // f0,f1 shared faces (-1 none), offsets of i ; returns smallest k_j-k_i or 1000
   auto&a=C[i];auto&b=C[j];double ps[2]={(double)a.fi,(double)a.fo};int first=0,ns=0;for(int x=0;x<2;x++){int f=x?a.fo:a.fi;if(f==b.fi||f==b.fo){ns++;int o=f==f0?o0:o1;if(!first)first=o;ps[x]+=.1*o;}}
   double lo=min(ps[0],ps[1]),hi=max(ps[0],ps[1]);int c=(lo<b.fi&&b.fi<hi)+(lo<b.fo&&b.fo<hi);if(c!=1)return 1000;int da=b.a-a.a;if(ns==2)return fl(((first>0)==(sg==1)?4:0)-sg*da,4);return fl(-sg*da,4)+1;};
  auto sh=[&](int i,int j,int f){return f==C[j].fi||f==C[j].fo;};
  auto oth=[&](int i,int f){return C[i].fi==f?C[i].fo:C[i].fi;};
  for(int i=0;i<K;i++)for(int j:by[C[i].col]){auto&a=C[i];auto&b=C[j];int hi=max(a.zi,a.zo),lo=min(b.zi,b.zo);bool s0=sh(i,j,a.fi),s1=sh(i,j,a.fo);if(s0&&s1)continue;
   for(int mm=fl(hi-lo,nz)*nz;;mm+=nz){int d=lo+mm-hi;if(d<=0)continue;if(d>D)break;double M[2][4];
    if(!s0&&!s1){double zz=0;int k0=lim(i,j,0,-1,0,-1,1);if(k0==1000)continue;for(int g=0;g<2;g++){int k=lim(i,j,0,-1,0,-1,g?-1:1);for(int q=0;q<4;q++){double z=max(0.,k-ht(j,mm,q,g?-1:1)+ht(i,0,q,g?-1:1));if(LP){int c=lround(k-ht(j,mm,q,g?-1:1)+ht(i,0,q,g?-1:1));if(c+2*MM>0){auto a_=vr(i,0,q,g?-1:1),b_=vr(j,mm,q,g?-1:1);printf("C %d %d 1 %d %d %d %d %d\n",C[i].st,C[j].st,c,b_.first,-b_.second,a_.first,a_.second);}}tc+=z;zz+=z;}}if(zz>0){double h=share(i,j,1,1,1,d,d,A,zz*.25);AC[C[i].st]+=zz*.25*h;AC[C[j].st]+=zz*.25*(1-h);}continue;}
    int e=s0?a.fi:a.fo;static vector<array<int,5>>R;R.clear();int x=i,y=0,u=j,v=mm,f=e,en=-1;bool ok=0;
    while(R.size()<600){R.push_back({x,y,u,v,en});y+=C[x].fo==f?C[x].mx:C[x].mp;int nx=C[x].fo==f?C[x].nx:C[x].pv;v+=C[u].fo==f?C[u].mx:C[u].mp;int nu=C[u].fo==f?C[u].nx:C[u].pv;x=nx;u=nu;en=(f+2)%4;int g1=oth(x,en),g2=oth(u,en);if(g1!=g2){R.push_back({x,y,u,v,en});ok=1;break;}f=g1;}
    if(!ok)continue;
    auto first=[&](int x,int u,int e){return md(oth(x,e)-e,4)<md(oth(u,e)-e,4);};int le=en;bool s=first(i,j,e),t=first(x,u,le);if(s!=t)continue;
    {int dd=min(C[u].zi,C[u].zo)+(v-y)-max(C[x].zi,C[x].zo);if(dd>0&&dd<=D&&make_tuple(x,u,v-y)<make_tuple(i,j,mm))continue;}
    static vector<array<int,5>>OP[2][4];if(LP)for(auto&z:OP)for(auto&w:z)w.clear();int left=s?1:-1;for(auto&z:M)for(double&w:z)w=1000;
    for(size_t z=0;z<R.size();z++){int fin=R[z][4],fout=z+1<R.size()?(R[z+1][4]+2)%4:-1;for(int gg=0;gg<2;gg++){int sg=gg?-1:1;int k=lim(R[z][0],R[z][2],-left*0-left,fin,-left,fout,sg);if(z>0&&fout>=0){} if(k==1000)continue;if(LP)for(int q=0;q<4;q++){auto a_=vr(R[z][0],R[z][1],q,sg),b_=vr(R[z][2],R[z][3],q,sg);OP[gg][q].push_back({(int)lround(k-ht(R[z][2],R[z][3],q,sg)+ht(R[z][0],R[z][1],q,sg)),b_.first,-b_.second,a_.first,a_.second});}for(int q=0;q<4;q++)M[gg][q]=min(M[gg][q],k-ht(R[z][2],R[z][3],q,sg)+ht(R[z][0],R[z][1],q,sg));}}
    if(LP)for(auto&z:OP)for(auto&w:z){int mn=1000;for(auto&o:w)mn=min(mn,o[0]);if(w.empty()||mn+2*MM<=0)continue;printf("C %d %d %zu",C[i].st,C[j].st,w.size());for(auto&o:w)printf(" %d %d %d %d %d",o[0],o[1],o[2],o[3],o[4]);puts("");}
    double zz=0;for(auto&z:M)for(double w:z)if(w<999){w=max(0.,w);tc+=w;zz+=w;}if(zz>0){int d2=min(C[u].zi,C[u].zo)+(v-y)-max(C[x].zi,C[x].zo);double h=share(i,j,C[i].fo==e?1:-1,C[j].fo==e?1:-1,R.size(),d,d2,A,zz*.25);AC[C[i].st]+=zz*.25*h;AC[C[j].st]+=zz*.25*(1-h);}}}
 }
 r.c=(tj*.5+tc)/4.+line;if(BT!=0){int k=0;for(size_t c=0;c+1<cs.size();c++){int a=cs[c],L=cs[c+1]-a;for(int i=0;i<L;i++)k+=dr[a+i]==dr[a+(i+1)%L]&&dr[a+i]==dr[a+(i+2)%L];}r.n3=k;r.c+=BT*k;}if(SM){double b=-1e9;for(size_t c=0;c+1<cs.size();c++){int L=cs[c+1]-cs[c];double x=AC[c]/L;if(x>b){b=x;r.arg=c;}}r.c=b*r.E;}return r;}

double share(int i,int j,int di,int dj,int nc,int d1,int d2,int A,double c){auto&C=*CP;if(TB.empty()&&!REC)return .5;string a,b,k;int sg;collect(C[i],di,nc,A,a);collect(C[j],dj,nc,A,b);static unordered_map<string,pair<string,int>>ME;string raw=a+"|"+b+"|"+to_string(d1)+","+to_string(d2)+(nc==1?"s":"");auto it=ME.find(raw);if(it==ME.end()){canon(a,b,d1,d2,nc==1,k,sg);if(ME.size()>3000000)ME.clear();it=ME.emplace(raw,make_pair(k,sg)).first;}k=it->second.first;sg=it->second.second;if(REC)CN.push_back({C[i].st,C[j].st,c,k,sg});auto q=TB.find(k);double h=q==TB.end()?.5:q->second;return sg==0?.5:sg>0?h:1-h;}
void add(int v,const string&w){static const string L="ewnsud";for(char c:w){int d=L.find(c);m[v]|=1<<d;v=nb[v][d];m[v]|=1<<(d^1);}}
bool load(const string&l){stringstream s(l);int a,b,c;SK[0]=SK[1]=SK[2]=0;if(l[0]=='L'){string q;s>>q>>a>>b>>c>>SK[0]>>SK[1]>>SK[2];}else if(!(s>>a>>b>>c))return 0;setup(a,b,c);int v;string w;while(s>>v>>w)add(v,w);return 1;}
int main(int ac,char**av){for(int a=0;a<4;a++)for(int b=0;b<4;b++)AN[a][b]=a==b?0:(int)((lround(atan2(FY[b]-FY[a],FX[b]-FX[a])/(M_PI/4))+8)%8);
 for(int s=0;s<2;s++)for(int k=0;k<4;k++){for(int c=0;c<4;c++)PP[4*s+k][c]=md((s?-c:c)+k,4);PP[4*s+k][4]=4;PP[4*s+k][5]=5;}
 if(getenv("RULE")){ifstream f(getenv("RULE"));string w;int q,g;double v;while(f>>w>>q>>g>>v)RU[make_tuple(w,q,g)]=v;}
 if(getenv("TABLE")){ifstream f(getenv("TABLE"));string k;double v;while(f>>k>>v)TB[k]=v;}
 string l;if(string(av[1])=="data"){REC=1;while(getline(cin,l))if(load(l)){static vector<double>J;TB.clear();Res r=eval();if(r.bad)continue;int m=cs.size()-1;vector<double>jc(AC,AC+m);for(auto&c:CN){jc[c.lo]-=.5*c.c;jc[c.up]-=.5*c.c;}printf("P %d %zu %s\n",m,CN.size(),l.c_str());for(int c=0;c<m;c++)printf("%d %.6f ",cs[c+1]-cs[c],jc[c]);puts("");for(auto&c:CN)printf("%d %d %.6f %s %d\n",c.lo,c.up,c.c,c.k.c_str(),c.sg);}return 0;}
 if(string(av[1])=="lp"){MM=atof(av[2]);LP=1;while(getline(cin,l)){if(!load(l))continue;LP=0;Res r=eval();if(r.bad)continue;printf("P %s\nL",l.c_str());for(size_t c=0;c+1<cs.size();c++){bool st=1;for(int i=cs[c];i<cs[c+1];i++)st&=dr[i]==dr[cs[c]];printf(" %d %d",cs[c+1]-cs[c],(int)st);}puts("");LP=1;eval();}return 0;}
 if(string(av[1])=="check"){while(getline(cin,l))if(load(l)){Res r=eval();if(getenv("PS")&&!r.bad){for(size_t c=0;c+1<cs.size();c++){printf("Z %.6f ",AC[c]/(cs[c+1]-cs[c])/.75);for(int i=cs[c];i<cs[c+1];i++)putchar("ewnsud"[dr[i]]);puts("");}}printf("%.4f arg %d bad %d E %d %s\n",r.bad?-1:r.c/(.75*r.E),r.arg,r.bad,r.E,l.c_str());}return 0;}
 g.s=88172645463325252ull+atoll(av[1])*1000003;for(int i=0;i<20;i++)g.r();double secs=atof(av[2]);int MS=atoi(av[3]);vector<string>St;if(ac>4){ifstream f(av[4]);while(getline(f,l))St.push_back(l);}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double top=0;long ev=0,runs=0;map<int,int>H;
 while(el()<secs){runs++;bool rs=!St.empty()&&g.i(2);if(rs)load(St[g.i(St.size())]);else{int a=2+g.i(MS-1),b=2+g.i(MS-1),c=2+g.i(MS-1);if(a*b*c>150)continue;if(min({a,b,c})<3&&g.i(3)&&!SKEW)continue;SK[0]=SK[1]=SK[2]=0;if(SKEW){SK[0]=g.i(a);SK[1]=g.i(a);SK[2]=g.i(b);bool ok=1;for(int i=-6;i<7&&ok;i++)for(int j=-6;j<7&&ok;j++)for(int k=-6;k<7;k++)if((i||j||k)&&abs(i*a+j*SK[0]+k*SK[1])+abs(j*b+k*SK[2])+abs(k*c)<4){ok=0;break;}if(!ok)continue;}setup(a,b,c);
   for(int t=0;t<n/3;t++){int A=g.i(3),v=g.i(n);bool f=1;int x=v;do{f&=!m[x];x=nb[x][2*A];}while(x!=v);if(f&&g.i(2)){do{m[x]|=3<<(2*A);x=nb[x][2*A];}while(x!=v);}}}
  Res cur=eval();if(cur.bad&&!NOL)continue;if(cur.bad>=999)continue;double rb=0;string bs;auto sc=[&](const Res&r){return r.c-.75*r.E;};
  // score: maximise cost - tau*3E/4 ; a violation is worth positive score at tau=1
  int T=15000+g.i(30000);double T0=1+g.u()*1.5,tau=.8+.25*g.u();auto f=[&](const Res&r){return r.c-.75*tau*r.E;};
  for(int it=0;it<T;it++){double te=T0*pow(.08,it/(double)T);int v=g.i(n);int ch[8],cb[8],k=0;auto tg=[&](int x,int d){m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);ch[k]=x;cb[k++]=d;};
   int kind=g.i(20);if(kind==0){int A=g.i(3);if(NZ[A]>8)continue;int x=v;do{tg(x,2*A);x=nb[x][2*A];}while(x!=v);}
   else{int reps=kind<5?2:1;for(int q=0;q<reps;q++){int a=g.i(6),c=g.i(6);if(a/2==c/2)c=(c+2)%6;if(q)v=nb[v][g.i(6)];if(k>0&&0)break;int w=nb[v][a],v2=nb[v][c];tg(v,a);tg(v,c);tg(w,c);tg(v2,a);if(q==0&&reps==2)continue;}}
   bool ok=1;for(int q=0;q<k&&ok;q++){int x=ch[q],y=nb[x][cb[q]];for(int z:{x,y}){int p=__builtin_popcount(m[z]);ok&=p==0||p==2;}}
   auto undo=[&]{for(int q=k;q--;){int x=ch[q],d=cb[q];m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);}};
   if(!ok){undo();continue;}Res r=eval();ev++;if(r.bad>cur.bad||(r.bad&&r.bad>=999)){undo();continue;}double dl=(r.bad||cur.bad)?0:f(r)-f(cur);if(dl>=0||g.u()<exp(dl/te)){cur=r;double x=r.bad?0:r.c/(.75*r.E);if(x>rb+1e-9){rb=x;eval(false);bs=dump();}}else undo();}
  H[(int)(rb*20+1e-6)]++;if(rb>top+1e-6||rb>1+1e-6){top=max(top,rb);printf("%.4f %s\n",rb,bs.c_str());fflush(stdout);}}
 printf("runs %ld evals %ld best %.4f hist(1/20):",runs,ev,top);for(auto&x:H)printf(" %.2f:%d",x.first/20.,x.second);puts("");}
