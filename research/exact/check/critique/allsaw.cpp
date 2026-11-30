#include <cstdio>
#include <cstdlib>
#include <cstring>
static const int DX[6]={1,-1,0,0,0,0}, DY[6]={0,0,1,-1,0,0}, DZ[6]={0,0,0,0,1,-1};
static unsigned char occ[64][64][64]; int N; long long cnt;
void dfs(int i,int x,int y,int z){
  int R=N-i;
  if(R==0){ if(!x&&!y&&!z) cnt++; return; }
  for(int d=0;d<6;d++){
    int a=x+DX[d],b=y+DY[d],c=z+DZ[d];
    if(R==1){ if(!a&&!b&&!c) cnt++; continue; }
    if(abs(a)+abs(b)+abs(c)>R-1) continue;
    if(occ[a+32][b+32][c+32]) continue;
    occ[a+32][b+32][c+32]=1; dfs(i+1,a,b,c); occ[a+32][b+32][c+32]=0;
  }
}
int main(int argc,char**argv){
  for(N=4;N<=atoi(argv[1]);N+=2){ memset(occ,0,sizeof occ); occ[32][32][32]=1; cnt=0; dfs(0,0,0,0);
    printf("n=%d closed SAW words from origin=%lld  /(2n) = %.3f\n",N,cnt,(double)cnt/(2.0*N)); }
}
