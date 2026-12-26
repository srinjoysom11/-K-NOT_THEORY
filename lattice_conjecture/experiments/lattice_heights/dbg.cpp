#define main main0
#include "allwords.cpp"
#undef main
int main(int c,char**v){G=atoi(v[1]);K=8;B=1500;for(int i=2;i<c;i++){vector<int>w;for(char*p=v[i];*p;p++)w.push_back(string("ewnsud").find(*p));int n=w.size();double tot=0;printf("%s",v[i]);
 for(int A=0;A<3;A++){St s;int cur,x,st=0;while(w[st]==w[(st+1)%n])st++; x=w[st];cur=w[(st+1)%n];
  if(ax(x)==A)s[Cf{1,0,0,99,3,{}}]=0;else s[Cf{0,0,0,99,0,{}}]=0; stepAxis(s,A,x,cur^0,cur); 
  long T=0,T1=0;int R=8;for(int r=0;r<R*n;r++){int b=w[(st+2+r)%n];int g=stepAxis(s,A,cur,x,b);if(b!=cur){x=cur;cur=b;}T+=g;if(r==R/2*n-1)T1=T;}
  double p=(T-T1)/(double)(R/2*n)/4/G;printf(" ax%d %.4f",A,p);tot+=p;}
 printf(" total %.4f\n",tot);}}
