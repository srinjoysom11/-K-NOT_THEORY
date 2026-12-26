// min over directions of (turning + worst disjoint conflict payments), per axis, periodic words.
// G = grid steps per 1/4 half-turn. Costs in units 1/(4G). Slope 4 <=> total <= G per edge.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
const char*LT="ewnsud"; int G=1; const int R=6;
int ax(int c){return c/2;} int sg(int c){return c&1?-1:1;}
int q(int a,int b,int A){return a==b?0:(ax(a)==(A+1)%3?1:-1)*sg(a)*sg(b);} // left turn +1
bool good(const V&w){int n=w.size();for(int i=0;i<n;i++)if((w[(i+1)%n]^1)==w[i]||(w[(i+2)%n]^1)==w[i])return 0;
 set<array<int,3>>S;array<int,3>p{0,0,0};for(int r=0;r<8;r++)for(int c:w){p[ax(c)]+=sg(c);if(!S.insert(p).second)return 0;}return 1;}
// returns min cost (per R/2.. scaled by 2) for axis A
double axisCost(const V&w,int A,string*desc=0){
 int n=w.size(); bool anyv=0,anyh=0; for(int c:w)(ax(c)==A?anyv:anyh)=1; if(!anyh)return 0;
 auto W=[&](int i){return w[((i%n)+n)%n];};
 // vertex i between edge i-1 and i; free iff both horizontal
 V fr;for(int i=0;i<n;i++)if(ax(W(i-1))!=A&&ax(W(i))!=A)fr.push_back(i);
 int k=fr.size(); V off(n,0),lo(n,0),hi(n,0); // off = direction minus direction of edge i-1
 for(int i:fr){int t=q(W(i-1),W(i),A)*2*G; if(t==0){lo[i]=-G;hi[i]=G;}else{lo[i]=min(0,t);hi[i]=max(0,t);}off[i]=lo[i];}
 // vertical joints
 struct J{int a,c,l;};vector<J>js;
 if(anyv)for(int i=0;i<n;i++)if(ax(W(i))!=A&&ax(W(i+1))==A){int j=i+1;while(ax(W(j))==A)j++;js.push_back({i,j,j-i-1});}
 double best=1e9;V bo;
 while(1){
  int T=0;
  for(int i=0;i<n;i++)if(ax(W(i-1))!=A&&ax(W(i))!=A&&ax(W(i+1))!=A){int d=q(W(i-1),W(i),A)*2*G+off[(i+1)%n]-off[i];T+=abs(d);}
  for(auto&j:js){ if(ax(W(j.a))==ax(W(j.c))&&W(j.a)!=W(j.c))continue;
   int x=ax(W(j.a-1))!=A?off[j.a%n]-q(W(j.a-1),W(j.a),A)*2*G:0; int y=ax(W(j.c+1))!=A?off[(j.c+1)%n]:0;
   int t=q(W(j.a),W(j.c),A)*2*G+y-x; T+=max(0,abs(t)-2*G*j.l);}
  if(T<best*n/1.0||best>1e8){
   // packing on R periods
   int N=R*n; vector<double>f(N+1,0); // f[v]: best using vertices <v
   for(int v=0;v<N;v++){f[v+1]=max(f[v+1],f[v]);
    if(ax(W(v-1))==A||ax(W(v))==A)continue;
    int s1=q(W(v-1),W(v),A); int ang=0,amin=0,amax=0; // edge angles rel. to edge v
    int o0=off[v%n]-s1*2*G; int mx=o0,mn=o0;
    for(int u=v+1;u<N&&u<=v+n+2;u++){ if(ax(W(u))==A)break;
     int o=ang+off[u%n]; mx=max(mx,o);mn=min(mn,o);
     int s2=q(W(u-1),W(u),A); int ref=(amin+amax)/2;
     for(int S:{1,-1}){ // S=+1: crosses from right to left. start corner: turned right on entry (came from right => turn is... ) 
       // coming from the right side of the path means the strand turned RIGHT->? heading along path after a left/right turn:
       // previous edge heads left (+) when it comes from the right, so the turn at v is to the right: s1=-1
       bool cs=(s1==-S),ce=(s2==S); if(s1==S||s2==-S)continue;
       int psi=S>0?mx-ref:ref-mn; psi=max(psi,0);
       int pay=cs&&ce?max(0,2*G-psi):(cs||ce)?max(0,G-psi):0;
       f[u+1]=max(f[u+1],f[v]+pay);}
     ang+=s2*2*G;amin=min(amin,ang);amax=max(amax,ang);} }
   double P=(f[N]-f[2*n])/(R-2); double c=T+2*P; if(c<best){best=c;bo=off;}
  }
  int z=0;while(z<k&&off[fr[z]]==hi[fr[z]]){off[fr[z]]=lo[fr[z]];z++;} if(z==k)break; off[fr[z]]++;
 }
 if(desc){*desc="";for(int i:fr)*desc+=to_string(bo[i])+" ";}
 return best;}
int main(int c,char**v){G=atoi(v[1]);
 auto rep=[&](V w){double t=0;for(int A=0;A<3;A++)t+=axisCost(w,A);return t/w.size()/G/4;};
 if(!isalpha(v[2][0])){int n=atoi(v[2]);int part=atoi(v[3]);vector<pair<double,string>>out;long cnt=0;V w(n);
  function<void(int)>rec=[&](int i){ if(i==n){ V b=w;for(int r=1;r<n;r++){V x(w.begin()+r,w.end());x.insert(x.end(),w.begin(),w.begin()+r);
     // canonical under relabelling
     auto can=[&](V y){int mp[6];fill(mp,mp+6,-1);int nx=0;for(int&e:y){if(mp[e]<0){mp[e]=2*nx;mp[e^1]=2*nx+1;nx++;}e=mp[e];}return y;}; if(can(x)<w)return;}
     if(!good(w))return; if(cnt++%4!=part)return; string s;for(int e:w)s+=LT[e];out.push_back({rep(w),s});return;}
   int mxa=-1;for(int j=0;j<i;j++)mxa=max(mxa,w[j]/2);
   for(int e=0;e<6;e++){if(e/2>mxa+1||(e/2==mxa+1&&(e&1)))continue;w[i]=e;if(i&&(w[i-1]^1)==e)continue;if(i>1&&(w[i-2]^1)==e)continue;rec(i+1);}};
  rec(0);sort(out.rbegin(),out.rend());int bad=0;for(auto&o:out)bad+=o.first>.25+1e-9;printf("n=%d part %d words %ld above 1/4: %d top:",n,part,cnt,bad);for(int i=0;i<4&&i<(int)out.size();i++)printf(" %s %.4f",out[i].second.c_str(),out[i].first);puts("");
 } else for(int i=2;i<c;i++){V w;for(char*p=v[i];*p;p++)w.push_back(strchr(LT,*p)-LT);printf("%s good=%d",v[i],good(w));for(int A=0;A<3;A++){string d;double x=axisCost(w,A,&d);printf(" | axis%d %.4f [%s]",A,x/w.size()/G/4,d.c_str());}printf(" total %.4f\n",rep(w));}
}
