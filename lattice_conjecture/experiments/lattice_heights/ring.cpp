// one ring P + lattice of translates; find degree (number of linked translates)
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> P;
int DX[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
int n; vector<int> s; vector<P> p; set<vector<P>> seen; long np=0; map<int,int> bestdeg; long shown=0;
P add(P a,P b,int k=1){return {a[0]+k*b[0],a[1]+k*b[1],a[2]+k*b[2]};}
int lk(P v){ // project along generic perturbed z : shift second by (e1,e2), z edges are points -> crossings only between x and y edges
  int t=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++){ int a=s[i],b=s[j]; if(a>=4||b>=4||a/2==b/2)continue;
    P A=p[i],C=add(p[j],v); // second curve shifted by (+.5-eps ...) use (.3,.4)
    double x0,y0; bool hit; 
    if(a<2){ double l=min(p[i][0],p[i+1][0]); double X=C[0]+.3,Y=min(C[1],add(p[j+1],v)[1])+.4; hit=X>l&&X<l+1&&A[1]>Y&&A[1]<Y+1; }
    else { double l=min(p[i][1],p[i+1][1]); double Y=C[1]+.4,X=min(C[0],add(p[j+1],v)[0])+.3; hit=Y>l&&Y<l+1&&A[0]>X&&A[0]<X+1; }
    if(!hit||A[2]<C[2])continue; if(A[2]==C[2]) continue; // same level never both: shift negligible? handled by symmetry check
    int cr=DX[a][0]*DX[b][1]-DX[a][1]*DX[b][0]; t+=cr; }
  return t; }
void run(){ np++; set<P> S(p.begin(),p.end()-1); vector<pair<P,int>> V; set<P> bad; map<P,int> L;
  for(auto&a:S)for(auto&b:S)bad.insert(add(a,b,-1));
  for(int x=-6;x<=6;x++)for(int y=-6;y<=6;y++)for(int z=-6;z<=6;z++){P v={x,y,z}; if(bad.count(v))continue; int l=lk(v); if(l){L[v]=l;V.push_back({v,l});}}
  for(size_t i=0;i<V.size();i++)for(size_t j=i+1;j<V.size();j++){ P a=V[i].first,b=V[j].first;
    if(a<P{0,0,0}||b<P{0,0,0})continue; int c0=a[1]*b[2]-a[2]*b[1],c1=a[2]*b[0]-a[0]*b[2],c2=a[0]*b[1]-a[1]*b[0]; if(!c0&&!c1&&!c2)continue;
    bool ok=true;int d=0; set<P> done; for(int k=-6;k<=6&&ok;k++)for(int m=-6;m<=6&&ok;m++){ if(!k&&!m)continue; P v; for(int q=0;q<3;q++)v[q]=k*a[q]+m*b[q]; if(bad.count(v))ok=false; else {auto it=L.find(v); if(it!=L.end())d++;} }
    if(ok&&(d>bestdeg[n]||(d==bestdeg[n]&&shown++<5))){bestdeg[n]=d;string w;for(int e:s)w+="ewnsud"[e];printf("n=%d deg=%d ratio=%.3f %s a=%d,%d,%d b=%d,%d,%d\n",n,d,double(n)/d,w.c_str(),a[0],a[1],a[2],b[0],b[1],b[2]);fflush(stdout);} } }
void rec(int i,int mx){ P e=p[i]; if(abs(e[0])+abs(e[1])+abs(e[2])>n-i)return; if(i==n){run();return;}
  for(int a=0;a<6;a++){int ax=a/2;if(ax>mx+1)continue;if(ax==mx+1&&a%2)continue;if(i&&(s[i-1]^1)==a)continue;
    P q=add(p[i],P{DX[a][0],DX[a][1],DX[a][2]});bool ok=true;for(int j=(i+1==n);j<=i;j++)if(p[j]==q)ok=false;if(i+1==n&&q!=P{0,0,0})ok=false;if(!ok)continue;
    s[i]=a;p[i+1]=q;rec(i+1,max(mx,ax));}}
int main(int c,char**v){n=atoi(v[1]);s.assign(n,0);p.assign(n+1,P{0,0,0});rec(0,-1);printf("done n=%d polys(rooted)=%ld bestdeg=%d\n",n,np,bestdeg[n]);}
