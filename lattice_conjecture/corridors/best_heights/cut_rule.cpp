// Finite cut rule. rule N mode rho cap ncycles seed valuefiles...
// state = word x of N letters (no reversal, self-avoiding, up to 48 symmetries); u(x)[p], 3<=p<=N-3: limit of cost - rho*sites at cut p.
// mode T: bisect threshold in [rho,cap2]; mode C: at rho, iterate to cap, print words on worst cycles
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef uint64_t U;typedef float F;
int N,M,NP;const char*L="ewnsud";static int LT[256];
U pack(const char*s,int n){U r=1;for(int i=0;i<n;i++)r=r*8+LT[(int)s[i]];return r;}
void normv(const int*w,int n,int*o){int m[6];fill(m,m+6,-1);int k=0;for(int i=0;i<n;i++){int c=w[i];if(m[c]<0){m[c]=2*k;m[c^1]=2*k+1;k++;}o[i]=m[c];}}
U pk(const int*w,int n){U r=1;for(int i=0;i<n;i++)r=r*8+w[i];return r;}
vector<array<signed char,20>>W;unordered_map<U,int>ix;vector<F>v;vector<int>ps,pr;int id[24][24];
int n;template<class G>void par(int n,G g){int T=getenv("THR")?atoi(getenv("THR")):4;vector<thread>t;for(int k=0;k<T;k++)t.emplace_back([=]{for(int i=(long)n*k/T;i<(long)n*(k+1)/T;i++)g(i);});for(auto&x:t)x.join();}
vector<F>u;
int run(F rho,F cap,int R,double&mx){int Q=M+1;u.assign((size_t)n*Q,0);vector<F>w(u.size());int r;for(r=0;r<R;r++){atomic<int>ch{0};
 par(n,[&](int j){F t[16];int a=ps[j],b=ps[j+1];if(a==b){for(int p=0;p<Q;p++)t[p]=0;}else{for(int p=0;p<M;p++){F m=-1;for(int e=a;e<b;e++)m=max(m,u[(size_t)pr[e]*Q+p+1]);t[p]=m;}t[M]=1e9;}
  const F*vv=&v[(size_t)j*NP];for(int p=1;p<=M;p++)for(int c=0;c<p;c++)t[p]=min(t[p],t[c]+vv[id[c][p]]-rho*(p-c));
  bool h=0;for(int p=0;p<Q;p++){F z=min(cap,max(u[(size_t)j*Q+p],t[p]));if(z>u[(size_t)j*Q+p]+1e-6)h=1;w[(size_t)j*Q+p]=z;}if(h)ch=1;});
 swap(u,w);if(!ch)break;if(r%20==19){F m=0;for(F x:u)m=max(m,x);if(m>=cap-1e-6)break;}}
 mx=0;for(F x:u)mx=max(mx,(double)x);return r;}
int main(int ac,char**av){for(int i=0;i<6;i++)LT[(int)L[i]]=i;N=atoi(av[1]);string mode=av[2];F rho=atof(av[3]),cap=atof(av[4]);int nc=atoi(av[5]);int seed=atoi(av[6]);M=N-6;NP=0;for(int a=0;a<=M;a++)for(int b=a+1;b<=M;b++)id[a][b]=NP++;
 ifstream f("words"+to_string(N));string s;while(f>>s){array<signed char,20>a{};for(int i=0;i<N;i++)a[i]=LT[(int)s[i]];ix[pack(s.c_str(),N)]=W.size();W.push_back(a);}n=W.size();if(!n){fprintf(stderr,"no words: file words%d is missing or empty\n",N);return 2;}
 v.assign((size_t)n*NP,9);vector<char>top(n,0);
 for(int q=7;q<ac;q++){ifstream g(av[q]);unordered_map<U,int>D;vector<F>X;int K=0,m=0;while(getline(g,s)){istringstream i(s);string w;i>>w;K=w.size();int z=(K-6)*(K-5)/2;vector<F>y(z);bool ok=1;for(F&t:y)if(!(i>>t))ok=0;if(!ok)continue;m=z;D[pack(w.c_str(),K)]=X.size();X.insert(X.end(),y.begin(),y.end());}
  if(!K)continue;int MK=K-6;par(n,[&](int j){int w[20],o[20];for(int i=0;i<N;i++)w[i]=W[j][i];for(int t=0;t+K<=N;t++){normv(w+t,K,o);auto it=D.find(pk(o,K));if(it==D.end())continue;if(K==N)top[j]=1;const F*y=&X[it->second];int k=0;for(int a=0;a<MK;a++)for(int l=1;l<=MK-a;l++,k++){F&z=v[(size_t)j*NP+id[t+a][t+a+l]];z=min(z,y[k]+1e-5f);}}});}
 // MIX=b: weighted average with 6 alpha <= L + C, i.e. cost (1+corner)/2 per site, in units of 3/4
 if(getenv("MIX")){F b=atof(getenv("MIX"));par(n,[&](int j){F s[24];s[0]=0;for(int i=0;i<M;i++)s[i+1]=s[i]+(W[j][i+3]!=W[j][i+2]?4/3.f:2/3.f);for(int c=0;c<M;c++)for(int d=c+1;d<=M;d++){F&z=v[(size_t)j*NP+id[c][d]];if(z<8.9f)z=(1-b)*z+b*(s[d]-s[c]);}});}
 vector<vector<int>>P(n);for(int j=0;j<n;j++){int w[20],o[20];for(int i=0;i<N;i++)w[i]=W[j][i];for(int c=0;c<6;c++){w[N]=c;normv(w+1,N,o);auto it=ix.find(pk(o,N));if(it!=ix.end())P[it->second].push_back(j);}}
 ps.push_back(0);for(auto&p:P){sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());pr.insert(pr.end(),p.begin(),p.end());ps.push_back(pr.size());}
 double mx;long nt=0;for(char c:top)nt+=c;fprintf(stderr,"states %d edges %zu refined %ld\n",n,pr.size(),nt);
 if(mode=="T"){F lo=rho,hi=nc/1000.;while(hi-lo>.001){F r=(lo+hi)/2;int k=run(r,cap,20000,mx);if(mx>=cap-1e-6||k==20000)lo=r;else hi=r;}int k=run(hi,cap,20000,mx);printf("N %d threshold %.4f largest excess %.3f rounds %d\n",N,hi,mx,k);return 0;}
 int k=run(rho,cap,20000,mx);if(mx<cap-1e-6){if(getenv("DUMP")){FILE*g=fopen(getenv("DUMP"),"wb");fwrite(u.data(),4,u.size(),g);fclose(g);}printf("BOUNDED rho %.4f largest excess %.4f rounds %d\n",rho,mx,k);return 0;}
 int Q=M+1;fprintf(stderr,"diverges after %d rounds\n",k);mt19937 rg(seed);vector<pair<F,int>>o;for(int j=0;j<n;j++)o.push_back({-u[(size_t)j*Q+M],j});
 double th=cap*.5;vector<int>st;for(auto&x:o)if(-x.first>th)st.push_back(x.second);shuffle(st.begin(),st.end(),rg);set<int>out;
 // walk back; choose worst predecessor with small random noise
 for(int c=0;c<nc&&c<(int)st.size();c++){int x=st[c],p=M;unordered_map<long,int>seen;vector<int>path;for(int g=0;g<3000;g++){long key=(long)x*Q+p;if(seen.count(key)){for(size_t i=seen[key];i<path.size();i++)out.insert(path[i]);if(getenv("CYC")){fprintf(stderr,"CYC");for(size_t i=path.size();i-->(size_t)seen[key];){fputc(' ',stderr);for(int z=0;z<N;z++)fputc(L[(int)W[path[i]][z]],stderr);}fputc('\n',stderr);}break;}seen[key]=path.size();path.push_back(x);
   F t[16];int by[16],a=ps[x],b=ps[x+1];if(a==b)break;for(int q=0;q<M;q++){F m=-1;by[q]=-1;for(int e=a;e<b;e++)m=max(m,u[(size_t)pr[e]*Q+q+1]);t[q]=m;}t[M]=1e9;by[M]=-1;
   for(int q=1;q<=M;q++)for(int d=0;d<q;d++){F z=t[d]+v[(size_t)x*NP+id[d][q]]-rho*(q-d);if(z<t[q]){t[q]=z;by[q]=d;}}
   while(by[p]>=0)p=by[p];
   F m=-1e9;int y=-1;for(int e=a;e<b;e++){F z=u[(size_t)pr[e]*Q+p+1]+(c%4?(rg()%1000)*1e-3f*.03f*(c%4):0);if(z>m)m=z,y=pr[e];}x=y;p++;}}
 int w=0;for(int j:out)if(!top[j]){for(int i=0;i<N;i++)putchar(L[(int)W[j][i]]);puts("");w++;}
 fprintf(stderr,"cycle words %zu, not refined yet %d\n",out.size(),w);}
