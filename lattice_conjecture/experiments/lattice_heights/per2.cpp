// infinite strands g (period u) and all translates by k*v. Seek alternating periodic projections with few edges per crossing.
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> P; typedef array<double,3> Q;
int DX[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
int n; vector<int> s; vector<P> p; vector<Q> dirs; const int R=6;
map<int,double> best; long shown=0;
P add(P a,P b,int k=1){return {a[0]+k*b[0],a[1]+k*b[1],a[2]+k*b[2]};}
double pr[2][3];
// crossings of projected g with all translates; returns c per period or -1
int test(const P&u,const P&v,const Q&d){
  Q a={d[1],-d[0],0}; Q b={d[1]*a[2]-d[2]*a[1],d[2]*a[0]-d[0]*a[2],d[0]*a[1]-d[1]*a[0]};
  auto X=[&](P q){return q[0]*a[0]+q[1]*a[1]+q[2]*a[2];}; auto Y=[&](P q){return q[0]*b[0]+q[1]*b[1]+q[2]*b[2];};
  auto Z=[&](P q){return q[0]*d[0]+q[1]*d[1]+q[2]*d[2];};
  if(fabs(X(u)*Y(v)-X(v)*Y(u))<1e-6) return -1;
  double ux=X(u),uy=Y(u),vx=X(v),vy=Y(v),det=ux*vy-uy*vx;
  vector<double> Ku(n+1),Kv(n+1); double lu=1e9,hu=-1e9,lv=1e9,hv=-1e9;
  for(int i=0;i<=n;i++){double x=X(p[i]),y=Y(p[i]);Ku[i]=(x*vy-y*vx)/det;Kv[i]=(ux*y-uy*x)/det;lu=min(lu,Ku[i]);hu=max(hu,Ku[i]);lv=min(lv,Kv[i]);hv=max(hv,Kv[i]);}
  int KR=(int)ceil(hv-lv),MR=(int)ceil(hu-lu); if(KR>12||MR>12) return -1;
  int first=-1,last=-1,c=0;
  for(int i=0;i<n;i++){ vector<pair<double,int>> cr; P A=p[i],B=p[i+1];
    double ax=X(A),ay=Y(A),bx=X(B)-ax,by=Y(B)-ay;
    for(int k=-KR;k<=KR;k++)for(int m=-MR;m<=MR;m++){ P t={k*v[0]+m*u[0],k*v[1]+m*u[1],k*v[2]+m*u[2]};
      for(int j=0;j<n;j++){ if(s[j]/2==s[i]/2) continue; if(!k&&!m&&j==i)continue;
        P C=add(p[j],t),D=add(p[j+1],t); if(C==A||C==B||D==A||D==B)continue;
        double cx=X(C),cy=Y(C),dx=X(D)-cx,dy=Y(D)-cy,den=bx*dy-by*dx; if(fabs(den)<1e-9)continue;
        double r=((cx-ax)*dy-(cy-ay)*dx)/den,q=((cx-ax)*by-(cy-ay)*bx)/den;
        if(r<=0||r>=1||q<=0||q>=1)continue;
        double z1=Z(A)+r*(Z(B)-Z(A)),z2=Z(C)+q*(Z(D)-Z(C)); if(!k) return -1; cr.push_back({r,z1>z2});}}
    sort(cr.begin(),cr.end());
    for(auto&x:cr){ if(first<0)first=x.second; else if(x.second==last) return -1; last=x.second; c++; } }
  if(c==0||c%2||first==last) return -1; return c/2; }
void run(){ P u=p[n]; if(u==P{0,0,0})return; 
  set<P> S; for(int i=0;i<n;i++)for(int m=-6;m<=6;m++)S.insert(add(p[i],u,m));
  if((int)S.size()!=13*n)return;
  for(int x=-4;x<=4;x++)for(int y=-4;y<=4;y++)for(int z=-4;z<=4;z++){ P v={x,y,z}; if(v<P{0,0,0}||v==P{0,0,0})continue;
    bool ok=true; for(int k=1;k<=R&&ok;k++)for(int i=0;i<n&&ok;i++)if(S.count(add(p[i],v,k)))ok=false; if(!ok)continue;
    for(auto&d:dirs){int c=test(u,v,d); if(c>0){ double r=double(n)/c; auto it=best.find(n);
      if(it==best.end()||r<it->second-1e-9||(r<4.01&&shown++<400)){best[n]=r; string w; for(int a:s)w+="ewnsud"[a]; printf("n=%d c=%d ratio=%.3f %s u=%d,%d,%d v=%d,%d,%d d=%.3f,%.3f,%.3f\n",n,c,r,w.c_str(),u[0],u[1],u[2],x,y,z,d[0],d[1],d[2]);fflush(stdout);} } } } }
void rec(int i,int mx){ if(i==n){run();return;}
  for(int a=0;a<6;a++){ int ax=a/2; if(ax>mx+1)continue; if(ax==mx+1&&a%2)continue; if(i&&(s[i-1]^1)==a)continue;
    P q=add(p[i],P{DX[a][0],DX[a][1],DX[a][2]}); bool ok=true; for(int j=0;j<=i;j++)if(p[j]==q)ok=false; if(!ok)continue;
    s[i]=a;p[i+1]=q;rec(i+1,max(mx,ax)); } }
int main(int c,char**v){ n=atoi(v[1]); int nd=atoi(v[2]); mt19937 g(5); normal_distribution<double> N; for(int i=0;i<nd;i++)dirs.push_back({N(g),N(g),N(g)});
  s.assign(n,0);p.assign(n+1,P{0,0,0}); rec(0,-1); printf("done n=%d\n",n);}
