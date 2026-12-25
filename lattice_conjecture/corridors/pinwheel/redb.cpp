// red Nx Ny Nz maxdepth  start word ... : shortest chain of corner flips (free fourth vertex) ending in a shortening move. Prints minimal local patterns.
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;int N[3],n;int VX[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};vector<array<int,6>>nb;vector<u8>m,o;
int id(int x,int y,int z){return ((x%N[0]+N[0])%N[0]*N[1]+(y%N[1]+N[1])%N[1])*N[2]+(z%N[2]+N[2])%N[2];}

struct M4{int v,a,c;};struct Nd{vector<u8>m;int par;M4 mv;int e;};
void app(vector<u8>&m,M4 q){int w=nb[q.v][q.a],v2=nb[q.v][q.c];auto tg=[&](int x,int d){m[x]^=1<<d;m[nb[x][d]]^=1<<(d^1);};tg(q.v,q.a);tg(q.v,q.c);tg(w,q.c);tg(v2,q.a);}
// change of length, or 9 if not allowed. face v,w,w2,v2
int typ(const vector<u8>&m,int v,int a,int c){int w=nb[v][a],v2=nb[v][c],w2=nb[w][c];int k=(m[v]>>a&1)+(m[v]>>c&1)+(m[w]>>c&1)+(m[v2]>>a&1);
 if(k==0||k==4)return 9;if(k==3)return -2;
 if(k==1){int s=0;for(int x:{v,w,v2,w2})s+=!m[x];return s==2?2:9;}
 bool l=m[v]>>c&1,r=m[w]>>c&1,b=m[v]>>a&1,o=m[v2]>>a&1;if((l&&r)||(b&&o))return 9;int f=(b&&l)?w2:(b&&r)?v2:(o&&l)?w:v;return m[f]?9:0;}

int main(int ac,char**av){for(int i=0;i<3;i++)N[i]=atoi(av[1+i]);int BUD=atoi(av[4]);long CAPS=atol(av[5]);n=N[0]*N[1]*N[2];nb.resize(n);m.assign(n,0);for(int x=0;x<N[0];x++)for(int y=0;y<N[1];y++)for(int z=0;z<N[2];z++)for(int d=0;d<6;d++)nb[id(x,y,z)][d]=id(x+VX[d][0],y+VX[d][1],z+VX[d][2]);
 string L="ewnsud";for(int i=6;i+1<ac;i+=2){int v=atoi(av[i]);string w=av[i+1];for(char ch:w){int d=L.find(ch);m[v]|=1<<d;v=nb[v][d];m[v]|=1<<(d^1);}}o=m;
 auto play=[&](const vector<M4>&P,set<int>*r){auto x=o;int e=0;for(auto&q:P){int t=typ(x,q.v,q.a,q.c);if(t==9)return 9;int w=nb[q.v][q.a],v2=nb[q.v][q.c],w2=nb[w][q.c];
   if(r){for(auto z:{make_pair(q.v,q.a),make_pair(q.v,q.c),make_pair(w,q.c),make_pair(v2,q.a)}){int s=z.first,d=z.second,u=nb[s][d];if((x[s]>>d&1)&&(o[s]>>d&1))r->insert((d&1)?u*8+(d^1):s*8+d);}
     for(int s:{q.v,w,v2,w2})if(!x[s]&&!o[s])r->insert(s*8+7);}
   app(x,q);e+=t;}return e;};

 vector<int>W;if(getenv("BOX")){int bx,by,bz,ox,oy,oz;sscanf(getenv("BOX"),"%d,%d,%d,%d,%d,%d",&bx,&by,&bz,&ox,&oy,&oz);vector<u8>in(n,0);for(int x=0;x<bx;x++)for(int y=0;y<by;y++)for(int z=0;z<bz;z++)in[id(x+ox,y+oy,z+oz)]=1;
  for(int v=0;v<n;v++)for(int a=0;a<6;a+=2)for(int c=a+2;c<6;c+=2)if(in[v]&&in[nb[v][a]]&&in[nb[v][c]]&&in[nb[nb[v][a]][c]])W.push_back(v*36+a*6+c);}
 double secs=atof(av[4]);mt19937_64 g(atol(av[5]));auto U=[&]{return uniform_real_distribution<>(0,1)(g);};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto prune=[&](vector<M4>&P){for(int w:{64,16,4,1})for(bool go=1;go;){go=0;for(int i=0;i+w<=(int)P.size();){auto R=P;R.erase(R.begin()+i,R.begin()+i+w);if(play(R,0)<0){P=R;go=1;}else i+=w;}}};
 vector<M4>B;size_t bs=1e9;long runs=0,since=0;double tb=0;
 while(el()<secs&&(B.empty()||(el()<tb*3+.3))){runs++;double b=.4+1.6*U();int len=1<<(int)(10+U()*12);auto x=o;vector<M4>P;int e=0;
  for(int s=0;s<len;s++){int v,a,c;if(W.size()){int q=W[g()%W.size()];v=q/36;a=q/6%6;c=q%6;}else{v=g()%n;a=2*(g()%3),c=2*(g()%3);}if(a==c)continue;if(a>c)swap(a,c);int q=typ(x,v,a,c);if(q==9)continue;if(q>0&&U()>exp(-b*q))continue;app(x,{v,a,c});P.push_back({v,a,c});e+=q;if(e<0)break;}
  if(e<0&&P.size()<6000){prune(P);set<int>r;play(P,&r);if(r.size()<bs){bs=r.size();B=P;if(!tb)tb=el();}}}
 if(B.empty()){printf("none %ld\n",runs);return 0;}auto P=B;
 set<int>r;play(P,&r);printf("moves %zu runs %ld pattern %zu\n",P.size(),runs,r.size());for(int q:r)printf("%d ",q);puts("");}
