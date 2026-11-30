// Brute-force check of the DMON tests, written from the paper's definitions.
// Letters 0..5 = e w n s u d.  Counts, for each even n: canonical polygons (DMON1-4), and those passing DMON5-7.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <cstring>
using namespace std;
static const int DX[6]={1,-1,0,0,0,0}, DY[6]={0,0,1,-1,0,0}, DZ[6]={0,0,0,0,1,-1};
int N; int w[64]; int vx[64],vy[64],vz[64];
static unsigned char occ[80][80][80];
long long cntCanon[40], cntPass[40], cntPass56[40]; // canonical, pass all, pass 5 only
long long ex[40]; char exw[40][64];
inline int ax(int a){return a>>1;}
inline bool greaterOrigin(int x,int y,int z){ if(z!=0) return z>0; if(y!=0) return y>0; return x>0; }
bool isVertex(int x,int y,int z,int n){ // among v_0..v_{n-1}
  for(int i=0;i<n;i++) if(vx[i]==x&&vy[i]==y&&vz[i]==z) return true; return false; }
bool dmon6(int n){
  // curtains: stretch starting at letter i of k+2 letters: a, s_1..s_k, -a ; 1<=k<=n-2
  for(int i=0;i<n;i++){
    int a=w[i];
    for(int k=1;k<=n-2;k++){
      int e=(i+k+1)%n; // index of last letter
      if(k>=1){
        // check s_k perpendicular to a (the letter at i+k) for all <= k, incrementally
        int s=w[(i+k)%n];
        if(ax(s)==ax(a)){ // not perpendicular: stretch can't extend further
          break;
        }
      }
      if(w[e]==(a^1)){
        // curtain a,s_1..s_k,-a ; interior points v_{i+j}-a for 2<=j<=k
        bool ok=false;
        for(int j=2;j<=k;j++){
          int idx=(i+j)%n;
          int x=vx[idx]-DX[a], y=vy[idx]-DY[a], z=vz[idx]-DZ[a];
          if(isVertex(x,y,z,n)){ok=true;break;}
        }
        if(!ok) return false;
      }
    }
  }
  return true;
}
bool dmon7(int n){
  for(int i=1;i<n;i++){
    int p=w[i-1], q=w[i];
    bool horizP = ax(p)!=2, horizQ = ax(q)!=2; // horizontal = e,w,n,s (axes 0,1)
    bool pat=false;
    if(p==4 && horizQ) pat=true;
    else if(horizP && q==5) pat=true;
    else if(p==2 && (q==0||q==1)) pat=true;
    else if((p==0||p==1) && q==3) pat=true;
    if(pat){
      int x=vx[i-1]+DX[q], y=vy[i-1]+DY[q], z=vz[i-1]+DZ[q];
      if(!isVertex(x,y,z,n)) return false;
    }
  }
  return true;
}
void closeCheck(int n){
  // vertices v_0..v_{n-1}, w[0..n-1], v_n=0 assumed
  // DMON4: w_0 < -w_{n-1} in order e<w<n<s<u<d  (letter codes already in that order)
  if(!(w[0] < (w[n-1]^1))) return;
  cntCanon[n]++;
  int c[3]={0,0,0}; for(int i=0;i<n;i++) c[ax(w[i])]++;
  bool d5 = (c[2]<=c[1] && c[1]<=c[0]);
  if(!d5) return;
  cntPass56[n]++;
  if(dmon6(n) && dmon7(n)){ cntPass[n]++; if(cntPass[n]<=1){ ex[n]=1; for(int i=0;i<n;i++) exw[n][i]="ewnsud"[w[i]]; exw[n][n]=0; } }
}
void dfs(int i){
  // prefix w[0..i-1] placed, head v_i
  int R=N-i;
  if(R==0){ if(vx[i]==0&&vy[i]==0&&vz[i]==0) closeCheck(N); return; }
  for(int d=0;d<6;d++){
    int x=vx[i]+DX[d], y=vy[i]+DY[d], z=vz[i]+DZ[d];
    if(R==1){ if(x!=0||y!=0||z!=0) continue; w[i]=d; vx[i+1]=x;vy[i+1]=y;vz[i+1]=z; closeCheck(N); continue; }
    if(!greaterOrigin(x,y,z)) continue;
    int l1=abs(x)+abs(y)+abs(z); if(l1>R-1) continue;
    int ox=x+40,oy=y+40,oz=z+40;
    if(occ[ox][oy][oz]) continue;
    occ[ox][oy][oz]=1; w[i]=d; vx[i+1]=x;vy[i+1]=y;vz[i+1]=z;
    dfs(i+1);
    occ[ox][oy][oz]=0;
  }
}
int main(int argc,char**argv){
  int nmax=atoi(argv[1]);
  for(N=4;N<=nmax;N+=2){
    memset(occ,0,sizeof occ);
    vx[0]=vy[0]=vz[0]=0; occ[40][40][40]=1;
    dfs(0);
    printf("n=%d canonical polygons=%lld  sorted-axes=%lld  pass DMON1-7=%lld",N,cntCanon[N],cntPass56[N],cntPass[N]);
    if(cntPass[N]) printf("  example %s",exw[N]);
    printf("\n"); fflush(stdout);
  }
}
