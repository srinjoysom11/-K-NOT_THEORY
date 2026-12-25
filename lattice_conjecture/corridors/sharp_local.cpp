// Is step 1 (least turning, then most sharp cells) local? Random self-avoiding-ish cyclic words; key = data of the cell and k neighbour cells on each side in one view.
#define ONE_
#define LIB
#include "sharp_or_cut_sides.cpp"
double EPS=1e-3;
double ruleview(View&V){int K=V.ce.size();vector<u8>done(K,0);for(int s0=0;s0<K;s0++)if(!done[s0]){vector<int>o;int c=s0;do{o.push_back(c);done[c]=1;c=V.ce[c].nx;}while(c!=s0);int L=o.size();auto can=[&](int c){return V.ce[c].turn&&V.ce[c].l<=1;};
   double bb=1e18;vector<u8>bu;if(L==1){V.u[s0]=can(s0);continue;}
   for(int f=0;f<=can(o[0]);f++){vector<array<double,2>>D(L);vector<array<int,2>>P(L);D[0]={1e18,1e18};V.u[o[0]]=f;D[0][f]=inside_(V,o[0])-EPS*f;
     for(int i=1;i<L;i++)for(int y=0;y<2;y++){D[i][y]=1e18;if(y&&!can(o[i]))continue;V.u[o[i]]=y;double in=inside_(V,o[i])-EPS*y;for(int x=0;x<2;x++){if(D[i-1][x]>1e17)continue;V.u[o[i-1]]=x;double q=D[i-1][x]+joint(V,o[i-1])+in;if(q<D[i][y]-1e-12){D[i][y]=q;P[i][y]=x;}}}
     V.u[o[0]]=f;for(int y=0;y<2;y++)if(D[L-1][y]<1e17){V.u[o[L-1]]=y;if(L>1)V.u[o[0]]=f;double q=D[L-1][y]+joint(V,o[L-1]);if(q<bb-1e-12){bb=q;bu.assign(L,0);int z=y;for(int i=L-1;i>=0;i--){bu[i]=z;if(i)z=P[i][z];}}}}
   for(int i=0;i<L;i++)V.u[o[i]]=bu[i];}
 return total(V);}
int main(){mt19937_64 g(7);setup(41,41,41);
 for(int rad=1;rad<=3;rad++){map<vector<int>,int>M;long cells=0,conf=0;string ex;for(int it=0;it<60000;it++){
   // open word as a path on a big torus is not closed; build a View by hand from a random cyclic word
   int L=10+g()%16;vector<int>w(L);bool ok=0;for(int tr=0;tr<200&&!ok;tr++){for(int&c:w)c=g()%6;ok=1;for(int i=0;i<L&&ok;i++){int a=w[i],b=w[(i+1)%L],c=w[(i+2)%L];if(a==(b^1)||a==(c^1))ok=0;}}
   if(!ok)continue;View V;V.A=2;V.B1=0;V.B2=1;int h=-1;for(int i=0;i<L;i++)if(w[i]<4){h=i;break;}if(h<0)continue;int i=h;do{int j=(i+1)%L,l=0,del=0;while(w[j]>>1==2){del+=w[j]==4?1:-1;l++;j=(j+1)%L;}Ce2 x{};x.in=w[i];x.out=w[j];x.l=l;x.del=del;x.nx=V.ce.size()+1;x.pv=(int)V.ce.size()-1;x.turn=(x.in>>1!=x.out>>1);V.ce.push_back(x);i=j;}while(i!=h);
   int K=V.ce.size();if(K<2*rad+3)continue;V.ce.back().nx=0;V.ce[0].pv=K-1;V.u.assign(K,0);V.inc.assign(K,{});ruleview(V);
   for(int c=0;c<K;c++){auto&x=V.ce[c];if(!x.turn||x.l>1)continue;vector<int>k;auto tq=[&](int q){auto&z=V.ce[q];int t=tv(V,z.in,z.out);if(z.in==(z.out^1))t=2;return 10*min(z.l,2)+t+2;};int q=c;for(int r=0;r<rad;r++)q=V.ce[q].pv;for(int r=0;r<=2*rad;r++){k.push_back(tq(q));q=V.ce[q].nx;}
     cells++;auto f=M.find(k);if(f==M.end())M[k]=V.u[c];else if(f->second!=V.u[c])conf++;}}
  printf("radius %d cells: %ld turning cells, %zu keys, conflicts %ld\n",rad,cells,M.size(),conf);
  if(rad==1){puts("rad 1 table (l:turn of prev,this,next -> sharp); turn: L left, R right, S straight, U reversal");for(auto&q:M){for(int z:q.first)printf("%d%c ",z/10,"?RSLU"[z%10]);printf("-> %d | ",q.second);}puts("");}}}
