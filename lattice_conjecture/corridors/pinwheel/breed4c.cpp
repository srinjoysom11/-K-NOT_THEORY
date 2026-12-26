// nf Nx Ny Nz budget cap start word ... : fewest square moves (never more than `budget` longer) to a shorter packing, or to one of the same length with lower cost X
#define ONE
#define main main_ml
#include "../separate_rule.cpp"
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
int main(int ac,char**av){g.seed(atoi(av[1]));double secs=atof(av[2]),runs=atof(av[3]);double t0=now();
 while(now()-t0<secs){int T[3];for(int&k:T)k=LO+g()%3;setup(T[0],T[1],T[2]);vector<u8>x(n,0);double X0=0;int E=0;
  // start: straight strands
  for(int tr=0;tr<60;tr++){int d=2*(g()%3),v=g()%n,q=v;bool ok=1;do{if(x[q])ok=0;q=nb[q][d];}while(q!=v);if(ok)do{x[q]|=1<<d;x[nb[q][d]]|=1<<(d^1);q=nb[q][d];}while(q!=v);}
  double w=U()<.5?.15:.05;auto sc=[&](double r,int E){return r+w*double(E)/n;};double r=tight(x,CAP,X0,E),f=r<0?-1:sc(r,E),t1=now();auto bx=x;double br=r,bX=X0;int bE=E,it=0;
  while(now()-t1<runs){it++;auto y=x;hot(y,300+g()%4000,-.3-U()*2,.3);double X1;int E1;double r1=tight(y,CAP,X1,E1);if(r1<0)continue;double f1=sc(r1,E1),temp=.012*(1-(now()-t1)/runs)+1e-4;if(f1>=f||U()<exp((f1-f)/temp)){f=f1;x=y;}if(r1>br){br=r1;bx=y;bX=X1;bE=E1;}}
  auto z=bx;double X2;int E2;double r2=tight(z,3000000,X2,E2);if(capped)printf("CAPPED ");                      // long check of the best one
  m=z;R R0=eval();printf("%.4f (before long check %.4f) E %d sites %d X %.2f C %d its %d torus %d %d %d ",r2,br,E2,n,X2,R0.C,it,T[0],T[1],T[2]);for(size_t k=0;k+1<cs.size();k++){printf("%d ",seq[cs[k]]);for(int j=cs[k];j<cs[k+1];j++)putchar("ewnsud"[dr[j]]);putchar(' ');}puts("");fflush(stdout);}}
