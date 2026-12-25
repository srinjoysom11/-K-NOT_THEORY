// nf Nx Ny Nz budget cap start word ... : fewest square moves (never more than `budget` longer) to a shorter packing, or to one of the same length with lower cost X
#define ONE
#define main main_ml
#include "../separate_rule.cpp"
#undef main
struct M4{int v,a,c;};
static void app(vector<u8>&m,M4 q){int w=nb[q.v][q.a],v2=nb[q.v][q.c];auto tg=[&](int x,int d){m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);};tg(q.v,q.a);tg(q.v,q.c);tg(w,q.c);tg(v2,q.a);}
static int typ(const vector<u8>&m,int v,int a,int c){int w=nb[v][a],v2=nb[v][c],w2=nb[w][c];int k=(m[v]>>a&1)+(m[v]>>c&1)+(m[w]>>c&1)+(m[v2]>>a&1);if(k==0||k==4)return 9;if(k==3)return -2;if(k==1){int s=0;for(int x:{v,w,v2,w2})s+=!m[x];return s==2?2:9;}
 bool l=m[v]>>c&1,r=m[w]>>c&1,b=m[v]>>a&1,o=m[v2]>>a&1;if((l&&r)||(b&&o))return 9;int f=(b&&l)?w2:(b&&r)?v2:(o&&l)?w:v;return m[f]?9:0;}
struct Nd{vector<u8>m;int par,e,d;M4 q;};
double X(const vector<u8>&x){m=x;eval();return ruled();}
int main(int ac,char**av){setup(atoi(av[1]),atoi(av[2]),atoi(av[3]));int BUD=atoi(av[4]);long CAP=atol(av[5]);int a0=atoi(av[1]),b0=atoi(av[2]),c0=atoi(av[3]);(void)a0;
 for(int i=6;i+1<ac;i+=2){int s=atoi(av[i]);walk(s/(b0*c0),s/c0%b0,s%c0,av[i+1],strlen(av[i+1]));}
 auto o=m;int E=0;for(int v=0;v<n;v++)E+=__builtin_popcount(o[v]);E/=2;double x0=X(o);vector<Nd>Q{{o,-1,0,0,{0,0,0}}};unordered_set<string>S{string(o.begin(),o.end())};int xl=-1,sh=-1;double xb=x0;
 for(size_t h=0;h<Q.size()&&(long)Q.size()<CAP&&sh<0;h++){auto cur=Q[h].m;int e=Q[h].e,d=Q[h].d;for(int v=0;v<n&&sh<0;v++)for(int a=0;a<6;a+=2)for(int c=a+2;c<6;c+=2){int t=typ(cur,v,a,c);if(t==9||e+t>BUD)continue;auto q=cur;app(q,{v,a,c});if(!S.insert(string(q.begin(),q.end())).second)continue;Q.push_back({q,(int)h,e+t,d+1,{v,a,c}});
   if(e+t<0){sh=Q.size()-1;break;}if(e+t==0&&xl<0){double x=X(q);if(x<x0-1e-9){xl=Q.size()-1;xb=x;}}}}
 printf("E %d X %.2f allowed %.2f | lower X: %s %d moves (X %.2f) | shorter: %s %d moves | states %zu\n",E,x0,E/4.,xl<0?"no":"yes",xl<0?0:Q[xl].d,xb,sh<0?"no":"yes",sh<0?0:Q[sh].d,Q.size());}
