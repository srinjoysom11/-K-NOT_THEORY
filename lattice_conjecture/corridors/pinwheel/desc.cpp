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

// descent: repeat "fewest moves (<=DEP, never more than 2 longer) to shorter, or same length and lower X" until stuck
int main(int ac,char**av){int DEP=atoi(av[1]);long CAP=atol(av[2]);string line;while(getline(cin,line)){stringstream ss(line);int a,b,c;ss>>a>>b>>c;setup(a,b,c);int s;string w;while(ss>>s>>w)walk(s/(b*c),s/c%b,s%c,w,w.size());
 auto o=m;auto len=[&](const vector<u8>&x){int E=0;for(int v=0;v<n;v++)E+=__builtin_popcount(x[v]);return E/2;};int E=len(o),E0=E;double x0=X(o),xs=x0;int st=0,mx=0;bool sh=0,capped=0;string hist;
 for(;;st++){vector<Nd>Q{{o,-1,0,0,{0,0,0}}};unordered_set<string>S{string(o.begin(),o.end())};int hit=-1;double xb=x0;
  for(size_t h=0;h<Q.size()&&hit<0;h++){if((long)Q.size()>CAP){capped=1;break;}auto cur=Q[h].m;int e=Q[h].e,d=Q[h].d;if(d>=DEP)break;for(int v=0;v<n&&hit<0;v++)for(int a=0;a<6;a+=2)for(int c=a+2;c<6;c+=2){int t=typ(cur,v,a,c);if(t==9||e+t>2)continue;auto q=cur;app(q,{v,a,c});if(!S.insert(string(q.begin(),q.end())).second)continue;Q.push_back({q,(int)h,e+t,d+1,{v,a,c}});
    if(e+t<0){hit=Q.size()-1;break;}if(e+t==0){double x=X(q);if(x<x0-1e-9){hit=Q.size()-1;xb=x;break;}}}}
  if(hit<0)break;capped=0;o=Q[hit].m;mx=max(mx,Q[hit].d);hist+=char('0'+Q[hit].d);if(Q[hit].e<0){sh=1;break;}x0=xb;}
 printf("%s E %d start X %.2f allowed %.2f -> %s X %.2f steps %d most moves %d %s%s\n",sh?"SHORTER":x0<=E/4.+1e-9?"OK":"STUCK",E0,xs,E0/4.,sh?"got shorter from":"stuck at",x0,st,mx,hist.c_str(),capped?" (cap)":"");fflush(stdout);if(!sh&&x0>E/4.+1e-9)fprintf(stderr,"%s\n",line.c_str());}}
