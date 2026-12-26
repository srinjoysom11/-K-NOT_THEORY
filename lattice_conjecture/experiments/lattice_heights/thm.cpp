// checks the explicit heights used in the proof: W(option) for 4 options; validity of order; average = E/2 + C/2 ; >= alpha
#include "W.hpp"
int main(){string nm,s;int al;long n=0,bad=0,badavg=0,badord=0,le=0,half=0;double worst=1e9;while(cin>>nm>>al>>s){auto w=word(s);int L=w.size();n++;int C=0;for(int i=0;i<L;i++)C+=w[i]/2!=w[(i+L-1)%L]/2;double tot=0;
 if(2*C<=L)half++;
 for(int ax=0;ax<3;ax++){int h=(ax+1)%3,k=(ax+2)%3,r=0;while(w[r]/2==w[(r+L-1)%L]/2)r++;vector<St>S;int p[3]={0,0,0};bool brk=true;int E=0,Cx=0;
  for(int i=0;i<L;i++){int c=w[(r+i)%L],a=c/2,sg=c%2?-1:1;int q[3]={p[0],p[1],p[2]};q[a]+=sg;int pa=w[(r+i+L-1)%L]/2;if(a==ax)E++;else if(pa!=ax&&pa!=a)Cx++;
   if(a!=ax){int t=a==h?0:1;int ln=t?h:k;if(!brk&&S.back().t==t){S.back().lo=min(S.back().lo,q[a]);S.back().hi=max(S.back().hi,q[a]);}else S.push_back({t,sg,p[ax],p[ln],min(p[a],q[a]),max(p[a],q[a])});brk=false;}else brk=true;copy(q,q+3,p);}
  int m=S.size();double avg=0;
  for(int par=0;par<2;par++)for(int g=-1;g<=1;g+=2){vector<int>H[2];for(int e=0;e<2;e++){H[e].resize(m);for(int i=0;i<m;i++){int z=S[i].z+1000;H[e][i]=((z+S[i].t+par)%2)?z+(e?-g:g):z; }}
   // H here has x: parity par, y: parity par+1 (doubled units)
   for(int e=0;e<2;e++)for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(S[i].t!=S[j].t&&S[i].z<S[j].z){int x=S[i].t==0?i:j,y=i+j-x;if(S[x].lo<=S[y].line&&S[y].line<=S[x].hi&&S[y].lo<=S[x].line&&S[x].line<=S[y].hi&&H[e][i]>=H[e][j])badord++;}
   int c=0;for(int j=0;j<m;j++){int q=(j+1)%m,a=H[0][q]-H[0][j],b=H[1][q]-H[1][j];if(S[j].t==S[q].t){if(S[j].s==S[q].s)c+=abs(a)+abs(b);else c+=min(abs(a-2)+abs(b+2),abs(a+2)+abs(b-2));}else{int t=(S[j].t==0?1:-1)*S[j].s*S[q].s;c+=abs(a-t)+abs(b+t);}}
   avg+=c/4./4;if(al&&c/4.<al)bad++;}
  if(fabs(avg-(E+Cx)/2.)>1e-9)badavg++;tot+=avg;}
 if(al){if((L+C)/6.<al)le++;worst=min(worst,(L+C)/6.-al);}}
 printf("polygons %ld  order violations %ld  average!=E/2+C/2: %ld  below alpha: %ld  (L+C)/6<alpha: %ld  min slack %.3f  C<=L/2: %ld\n",n,badord,badavg,bad,le,worst,half);}
