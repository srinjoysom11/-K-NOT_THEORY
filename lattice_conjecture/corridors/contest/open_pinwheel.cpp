#include <fstream>
// nf Nx Ny Nz budget cap start word ... : fewest square moves (never more than `budget` longer) to a shorter packing, or to one of the same length with lower cost X
#define ONE
#define main main_ml
#include "ml3.cpp"
#undef main
struct M4{int v,a,c;};
static void app(vector<u8>&m,M4 q){int w=nb[q.v][q.a],v2=nb[q.v][q.c];auto tg=[&](int x,int d){m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);};tg(q.v,q.a);tg(q.v,q.c);tg(w,q.c);tg(v2,q.a);}
static int typ(const vector<u8>&m,int v,int a,int c){int w=nb[v][a],v2=nb[v][c],w2=nb[w][c];int k=(m[v]>>a&1)+(m[v]>>c&1)+(m[w]>>c&1)+(m[v2]>>a&1);if(k==0||k==4)return 9;if(k==3)return -2;if(k==1){int s=0;for(int x:{v,w,v2,w2})s+=!m[x];return s==2?2:9;}
 bool l=m[v]>>c&1,r=m[w]>>c&1,b=m[v]>>a&1,o=m[v2]>>a&1;if((l&&r)||(b&&o))return 9;int f=(b&&l)?w2:(b&&r)?v2:(o&&l)?w:v;return m[f]?9:0;}

double X(const vector<u8>&x){m=x;R r=eval();return r.T+r.F;}

mt19937_64 g;int LO=getenv("LO")?atoi(getenv("LO")):3;double U(){return uniform_real_distribution<>(0,1)(g);}double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int len(const vector<u8>&x){int E=0;for(int v=0;v<n;v++)E+=__builtin_popcount(x[v]);return E/2;}
bool pick(int&v,int&a,int&c){v=g()%n;a=2*(g()%3);c=2*(g()%3);if(a==c)return 0;if(a>c)swap(a,c);return 1;}
void hot(vector<u8>&x,int steps,double mu,double rec){for(int s=0;s<steps;s++){int v,a,c;if(!pick(v,a,c))continue;int w=nb[v][a],v2=nb[v][c];int b=x[v]>>a&1,o=x[v2]>>a&1,l=x[v]>>c&1,r=x[w]>>c&1;int q;if((b&&o&&!l&&!r)||(l&&r&&!b&&!o)){if(U()>rec)continue;q=0;}else q=typ(x,v,a,c);if(q==9)continue;if(q<0&&U()>exp(mu*-q))continue;app(x,{v,a,c});}}

struct Nd{vector<u8>m;int e,d;};int DEP=atoi(getenv("DEP"));long CAP=4000;bool capped;
// local normal form: while some sequence of <=DEP square moves (never >2 longer) gives shorter, or same length and lower X, do it
double tight(vector<u8>&x,long cap,double&X0,int&E){capped=0;x=x;E=len(x);X0=X(x);
 for(;;){auto cl=[&]{m=x;eval();for(size_t k=0;k+1<cs.size();k++){int w[3]={0,0,0};for(int j=cs[k];j<cs[k+1];j++)w[dr[j]>>1]+=dr[j]&1?-1:1;if(!w[0]&&!w[1]&&!w[2])return true;}return false;};if(E<6||cl())return -1;
  vector<Nd>Q{{x,0,0}};unordered_set<string>S{string(x.begin(),x.end())};int hit=-1;double xb=0;capped=0;
  for(size_t h=0;h<Q.size()&&hit<0;h++){if((long)Q.size()>cap){capped=1;break;}auto cur=Q[h].m;int e=Q[h].e,d=Q[h].d;if(d>=DEP)break;for(int v=0;v<n&&hit<0;v++)for(int a=0;a<6;a+=2)for(int c=a+2;c<6;c+=2){int q=typ(cur,v,a,c);if(q==9||e+q>2)continue;auto y=cur;app(y,{v,a,c});if(!S.insert(string(y.begin(),y.end())).second)continue;Q.push_back({y,e+q,d+1});
    if(e+q<0){hit=Q.size()-1;xb=X(y);break;}if(e+q==0){double z=X(y);if(z<X0-1e-9){hit=Q.size()-1;xb=z;break;}}}}
  if(hit<0)return X0/E;x=Q[hit].m;X0=xb;E=len(x);}}

vector<float>TB(279936),T6(46656),T7(279936);
// what the present payments charge, per edge ; -1 if a forbidden word occurs ; list: the payments themselves (6 or 7 letter codes, 7 letters shifted by 46656)
double paid(const vector<u8>&x,vector<int>*list=0){static const int AXM[3][6]={{4,5,0,1,2,3},{2,3,4,5,0,1},{0,1,2,3,4,5}};m=x;MARK=1;eval();MARK=0;double s=0;long E=0;bool bad=0;for(size_t k=0;k+1<cs.size();k++){int L=cs[k+1]-cs[k];for(int i=0;i<L;i++){int w[7],h=0;for(int j=0;j<7;j++){w[j]=dr[cs[k]+((i+j-3)%L+L)%L];h=6*h+w[j];}if(TB[h]<0)bad=1;s+=TB[h];E++;int p0=seq[cs[k]+i],q=nb[p0][w[3]];
  for(int a=0;a<3;a++)for(int sg=0;sg<2;sg++){int v[7];for(int j=0;j<7;j++){v[j]=AXM[a][w[j]];if(sg&&v[j]>3)v[j]^=1;}int up=2*a;
   if(v[3]<4){if(v[4]>3||!(USED[q]>>(2*a+sg)&1))continue;int p=0;for(int j=1;j<7;j++)p=6*p+v[j];s+=T6[p]/3;if(list)list->push_back(p);}
   else if(v[2]<4&&v[4]<4){int lo=w[3]==up?p0:q;if(!(USED[lo]>>(2*a+sg)&1))continue;int p=0;for(int j=0;j<7;j++)p=6*p+v[j];s+=T7[p]/3;if(list)list->push_back(46656+p);}}}}
 return bad?-1:s/E;}
#ifdef FEAT
// for each straight joint with >2 used sides: all packings of equal length reached by <=DEP moves whose squares lie near it (within 2 of the joint in every direction) ; is the joint still there with >2 sides? best change of X
int main(){string l;while(getline(cin,l)){stringstream ss(l);int a,b,c,s;string w;ss>>a>>b>>c;setup(a,b,c);while(ss>>s>>w)walk(s/(b*c),s/c%b,s%c,w,w.size());auto x0=m;double X0=X(x0);paid(x0);auto U0=USED;
 auto nus=[&](const vector<u8>&x,const vector<u8>&U,int q){for(int d=0;d<6;d+=2)if(x[q]==(3<<d)){int u=0;for(int A=0;A<3;A++)if(A!=d>>1)u+=(U[q]>>(2*A)&1)+(U[q]>>(2*A+1)&1);return u;}return -1;};
 for(int q=0;q<n;q++){int u=nus(x0,U0,q);if(u<3)continue;auto near=[&](int v){int p[3]={v/(b*c),v/c%b,v%c},r[3]={q/(b*c),q/c%b,q%c};for(int k=0;k<3;k++){int d=abs(p[k]-r[k]);d=min(d,N[k]-d);if(d>2)return false;}return true;};
  int fr=0;for(int v=0;v<n;v++)if(near(v)&&!x0[v])fr++;
  vector<Nd>Q{{x0,0,0}};unordered_set<string>S{string(x0.begin(),x0.end())};int same=0,open=0,lower=0;double bo=99;map<double,int>H;
  for(size_t h=0;h<Q.size()&&Q.size()<60000;h++){auto cur=Q[h].m;int e=Q[h].e,d=Q[h].d;if(d>=DEP)break;for(int v=0;v<n;v++)if(near(v))for(int A=0;A<6;A+=2)for(int C=A+2;C<6;C+=2){int t=typ(cur,v,A,C);if(t==9||e+t>2)continue;auto y=cur;app(y,{v,A,C});if(!S.insert(string(y.begin(),y.end())).second)continue;Q.push_back({y,e+t,d+1});if(e+t==0){same++;double z=X(y)-X0;paid(y);if(nus(y,USED,q)<3){if(getenv("SHOW")){auto P=[&](int v){int p[3]={v/(b*c),v/c%b,v%c},r[3]={q/(b*c),q/c%b,q%c};printf("(");for(int k=0;k<3;k++){int g=((p[k]-r[k])%N[k]+N[k])%N[k];if(g>N[k]/2)g-=N[k];printf("%d%s",g,k<2?",":")");}};printf("SWAP dX %.1f dir %c new sites:",X(y)-X0,"ewnsud"[__builtin_ctz(x0[q])]);for(int v=0;v<n;v++)if(y[v]&&!x0[v])P(v);printf(" left:");for(int v=0;v<n;v++)if(!y[v]&&x0[v])P(v);printf(" new edges:");for(int v=0;v<n;v++)for(int f=0;f<6;f+=2)if((y[v]>>f&1)&&!(x0[v]>>f&1)){P(v);putchar("ewnsud"[f]);}printf(" gone edges:");for(int v=0;v<n;v++)for(int f=0;f<6;f+=2)if(!(y[v]>>f&1)&&(x0[v]>>f&1)){P(v);putchar("ewnsud"[f]);}puts("");}open++;bo=min(bo,z);H[z]++;}}}}
  printf("joint used %d free sites near %d equal-length changes %d, of these open it %d, best dX %.2f |",u,fr,same,open,open?bo:99.);int k=0;for(auto&z:H)if(k++<4)printf(" %.2f:%d",z.first,z.second);printf(" | %s\n",l.substr(0,60).c_str());}}}
#else
int main(int ac,char**av){g.seed(atoi(av[1]));{ifstream p(getenv("PRICE"),ios::binary);p.read((char*)TB.data(),4*TB.size());p.read((char*)T6.data(),4*T6.size());p.read((char*)T7.data(),4*T7.size());if(!p){puts("no prices");return 1;}}double secs=atof(av[2]),runs=atof(av[3]);ifstream f(av[4]);vector<string>L;string l;while(getline(f,l))L.push_back(l);double t0=now();
 while(now()-t0<secs){stringstream ss(L[g()%L.size()]);int a,b,c;ss>>a>>b>>c;setup(a,b,c);int s;string w;while(ss>>s>>w)walk(s/(b*c),s/c%b,s%c,w,w.size());auto seed=m,x=seed,bx=x;double f0=-1,br=-1,bX=0,X1;int E1,bE=0,it=0;double t1=now();
  while(now()-t1<runs){it++;auto y=(f0<0||U()<.3)?seed:x;int k=g()%4;if(it>1&&k)hot(y,k==1?20+g()%100:k==2?200:1500,-.3-U()*2,.3);double r1=tight(y,CAP,X1,E1);if(r1<0||capped)continue;double tr=r1;r1=paid(y);if(r1<0)continue;(void)tr;double temp=.01*(1-(now()-t1)/runs)+1e-4;if(r1>=f0||U()<exp((r1-f0)/temp)){f0=r1;x=y;}if(r1>br){br=r1;bx=y;bX=X1;bE=E1;}}
  if(br<0)continue;auto z=bx;double q=tight(z,200000,X1,E1);if(q<0)continue;double pd=paid(z);m=z;eval();printf("paid %.5f true %.4f (cap 4000: %.4f)%s E %d X %.2f its %d torus %d %d %d ",pd,q,br,capped?" CAPPED":"",E1,X1,it,a,b,c);for(size_t k=0;k+1<cs.size();k++){printf("%d ",seq[cs[k]]);for(int j=cs[k];j<cs[k+1];j++)putchar("ewnsud"[dr[j]]);putchar(' ');}puts("");fflush(stdout);}}

#endif
