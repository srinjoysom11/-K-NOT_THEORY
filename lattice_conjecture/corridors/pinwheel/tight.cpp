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
int main(int ac,char**av){ // seed secs perPackSecs
 mt19937_64 g(atoi(av[1]));double secs=atof(av[2]),per=atof(av[3]);auto U=[&]{return uniform_real_distribution<>(0,1)(g);};auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 auto len=[&](const vector<u8>&x){int E=0;for(int v=0;v<n;v++)E+=__builtin_popcount(x[v]);return E/2;};
 while(now()-t0<secs){int T[3];for(int&k:T)k=3+g()%3;setup(T[0],T[1],T[2]);auto x=m;
  // straight strands in random directions as a start
  for(int tr=0;tr<30;tr++){int d=2*(g()%3),v=g()%n,q=v;bool ok=1;do{if(x[q])ok=0;q=nb[q][d];}while(q!=v);if(ok)do{x[q]|=1<<d;x[nb[q][d]]|=1<<(d^1);q=nb[q][d];}while(q!=v);}
  double mu=-.5-2*U();int e=len(x);                                            // hot phase with reconnections: length is rewarded
  for(int s=0;s<200000;s++){int v=g()%n,a=2*(g()%3),c=2*(g()%3);if(a==c)continue;if(a>c)swap(a,c);int w=nb[v][a],v2=nb[v][c];int b=x[v]>>a&1,o=x[v2]>>a&1,l=x[v]>>c&1,r=x[w]>>c&1;int q;if((b&&o&&!l&&!r)||(l&&r&&!b&&!o))q=0;else q=typ(x,v,a,c);if(q==9)continue;if(q<0&&U()>exp(mu*-q))continue;app(x,{v,a,c});e+=q;}
  int E1=len(x);auto best=x;int eb=E1;
  // fixed topology: anneal to short
  double t1=now();int cur=E1;for(long s=0;now()-t1<per*.6;s++){double b=.3+2.5*double(s%100000)/100000;if(s%100000==0){x=best;cur=eb;}int v=g()%n,a=2*(g()%3),c=2*(g()%3);if(a==c)continue;if(a>c)swap(a,c);int q=typ(x,v,a,c);if(q==9||(q>0&&U()>exp(-b*q)))continue;app(x,{v,a,c});eb+=0;int en=0;(void)en;e=0;cur+=q;if(cur<eb){eb=cur;best=x;}}
  if(len(best)!=eb){puts("COUNT ERROR");return 1;}
  m=best;eval();{auto y=best;for(size_t k=0;k+1<cs.size();k++)if(cs[k+1]-cs[k]==4){int d0=dr[cs[k]],d2=dr[cs[k]+2];if(d0==(d2^1))for(int j=cs[k];j<cs[k+1];j++)y[seq[j]]=0;}best=y;eb=len(y);}if(eb<6)continue;
  // least X at this length : random walk, at most 2 longer
  x=best;double xb=X(x);int ex=0;auto bx=x;t1=now();bool sh=0;double xc=xb;for(;now()-t1<per*.4;){int v=g()%n,a=2*(g()%3),c=2*(g()%3);if(a==c)continue;if(a>c)swap(a,c);int q=typ(x,v,a,c);if(q==9||ex+q>2)continue;if(q>0&&U()>.3)continue;auto y=x;app(x,{v,a,c});ex+=q;if(ex<0){sh=1;break;}if(ex==0){double z=X(x);if(z<=xc+1e-9||U()<exp(-(z-xc)*4)){xc=z;if(z<xb-1e-9){xb=z;bx=x;}}else{x=y;ex-=q;}}}
  m=bx;R r=eval();if(!sh&&len(bx)!=eb){puts("COUNT ERROR");return 1;}if(!eb)continue;printf("%.4f E %d start %d X %.2f C %d torus %d %d %d%s ",xb/eb,eb,E1,xb,r.C,T[0],T[1],T[2],sh?" not-shortest":"");
  for(size_t k=0;k+1<cs.size();k++){printf("%d ",seq[cs[k]]);for(int j=cs[k];j<cs[k+1];j++)putchar("ewnsud"[dr[j]]);putchar(' ');}puts("");fflush(stdout);}}
