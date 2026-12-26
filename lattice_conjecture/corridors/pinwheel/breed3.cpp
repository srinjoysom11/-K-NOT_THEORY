// nf Nx Ny Nz budget cap start word ... : fewest square moves (never more than `budget` longer) to a shorter packing, or to one of the same length with lower cost X
#define ONE
#define main main_ml
#include "../separate_rule.cpp"
#undef main
struct M4{int v,a,c;};
static void app(vector<u8>&m,M4 q){int w=nb[q.v][q.a],v2=nb[q.v][q.c];auto tg=[&](int x,int d){m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);};tg(q.v,q.a);tg(q.v,q.c);tg(w,q.c);tg(v2,q.a);}
static int typ(const vector<u8>&m,int v,int a,int c){int w=nb[v][a],v2=nb[v][c],w2=nb[w][c];int k=(m[v]>>a&1)+(m[v]>>c&1)+(m[w]>>c&1)+(m[v2]>>a&1);if(k==0||k==4)return 9;if(k==3)return -2;if(k==1){int s=0;for(int x:{v,w,v2,w2})s+=!m[x];return s==2?2:9;}
 bool l=m[v]>>c&1,r=m[w]>>c&1,b=m[v]>>a&1,o=m[v2]>>a&1;if((l&&r)||(b&&o))return 9;int f=(b&&l)?w2:(b&&r)?v2:(o&&l)?w:v;return m[f]?9:0;}

double X(const vector<u8>&x){m=x;eval();return ruled();}

mt19937_64 g;int LO=getenv("LO")?atoi(getenv("LO")):3;double U(){return uniform_real_distribution<>(0,1)(g);}double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int len(const vector<u8>&x){int E=0;for(int v=0;v<n;v++)E+=__builtin_popcount(x[v]);return E/2;}
bool pick(int&v,int&a,int&c){v=g()%n;a=2*(g()%3);c=2*(g()%3);if(a==c)return 0;if(a>c)swap(a,c);return 1;}
void hot(vector<u8>&x,int steps,double mu,double rec){for(int s=0;s<steps;s++){int v,a,c;if(!pick(v,a,c))continue;int w=nb[v][a],v2=nb[v][c];int b=x[v]>>a&1,o=x[v2]>>a&1,l=x[v]>>c&1,r=x[w]>>c&1;int q;if((b&&o&&!l&&!r)||(l&&r&&!b&&!o)){if(U()>rec)continue;q=0;}else q=typ(x,v,a,c);if(q==9)continue;if(q<0&&U()>exp(mu*-q))continue;app(x,{v,a,c});}}
// shorten with fixed topology, drop 4-loops, then least X. returns X/E ; not shortest -> repeat
double tight(vector<u8>&x,long st,double&X0,int&E){for(int rep=0;rep<6;rep++){auto best=x;int eb=len(x),cur=eb;for(long s=0;s<st;s++){if(s%50000==0){x=best;cur=eb;}double b=.3+2.5*double(s%50000)/50000;int v,a,c;if(!pick(v,a,c))continue;int q=typ(x,v,a,c);if(q==9||(q>0&&U()>exp(-b*q)))continue;app(x,{v,a,c});cur+=q;if(cur<eb){eb=cur;best=x;}}
  m=best;eval();for(size_t k=0;k+1<cs.size();k++)if(cs[k+1]-cs[k]==4){int d0=dr[cs[k]],d2=dr[cs[k]+2];if(d0==(d2^1))for(int j=cs[k];j<cs[k+1];j++)best[seq[j]]=0;}
  x=best;E=len(x);if(E<6)return -1;
  m=best;eval();for(size_t k=0;k+1<cs.size();k++){int w[3]={0,0,0};for(int j=cs[k];j<cs[k+1];j++)w[dr[j]>>1]+=dr[j]&1?-1:1;if(!w[0]&&!w[1]&&!w[2])return -1;}  // no closed loops
  double xb=X(x),xc=xb;auto bx=x;int ex=0;bool sh=0;for(long s=0;s<st/40;s++){int v,a,c;if(!pick(v,a,c))continue;int q=typ(x,v,a,c);if(q==9||ex+q>2)continue;if(q>0&&U()>.3)continue;auto y=x;app(x,{v,a,c});ex+=q;if(ex<0){sh=1;break;}if(ex==0){double z=X(x);if(z<=xc+1e-9||U()<exp(-(z-xc)*4)){xc=z;if(z<xb-1e-9){xb=z;bx=x;}}else{x=y;ex-=q;}}}
  if(sh)continue;x=bx;X0=xb;return xb/E;}return -1;}
int main(int ac,char**av){g.seed(atoi(av[1]));double secs=atof(av[2]),runs=atof(av[3]);double t0=now();
 while(now()-t0<secs){int T[3];for(int&k:T)k=LO+g()%3;setup(T[0],T[1],T[2]);vector<u8>x(n,0);double X0=0;int E=0;
  // start: straight strands
  for(int tr=0;tr<60;tr++){int d=2*(g()%3),v=g()%n,q=v;bool ok=1;do{if(x[q])ok=0;q=nb[q][d];}while(q!=v);if(ok)do{x[q]|=1<<d;x[nb[q][d]]|=1<<(d^1);q=nb[q][d];}while(q!=v);}
  double w=U()<.5?.15:.05;auto sc=[&](double r,int E){return r+w*double(E)/n;};double r=tight(x,200000,X0,E);if(r>=0)r=tight(x,1500000,X0,E);double f=r<0?-1:sc(r,E),t1=now();auto bx=x;double br=r,bX=X0;int bE=E,it=0;
  while(now()-t1<runs){it++;auto y=x;hot(y,300+g()%4000,-.3-U()*2,.3);double X1;int E1;double r1=tight(y,150000,X1,E1);if(r1<0)continue;if(sc(r1,E1)>=f){r1=tight(y,1500000,X1,E1);if(r1<0)continue;}double f1=sc(r1,E1),temp=.012*(1-(now()-t1)/runs)+1e-4;if(f1>=f||U()<exp((f1-f)/temp)){f=f1;x=y;}if(r1>br){br=r1;bx=y;bX=X1;bE=E1;}}
  auto z=bx;double X2;int E2;double r2=tight(z,3000000,X2,E2);                      // long check of the best one
  m=z;R R0=eval();printf("%.4f (before long check %.4f) E %d sites %d X %.2f C %d its %d torus %d %d %d ",r2,br,E2,n,X2,R0.C,it,T[0],T[1],T[2]);for(size_t k=0;k+1<cs.size();k++){printf("%d ",seq[cs[k]]);for(int j=cs[k];j<cs[k+1];j++)putchar("ewnsud"[dr[j]]);putchar(' ');}puts("");fflush(stdout);}}
