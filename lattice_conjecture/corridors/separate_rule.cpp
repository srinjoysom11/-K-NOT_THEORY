#ifndef LIB
#define LIB
#endif
#include "sharp_or_cut_sides.cpp"
// fixed rule: least turning, and among those the largest (weight per sharp cell EPS) number of sharp cells; cyclic DP over each component and view
double EPS=1e-3;int BEST=0;
double ruleview(View&V){int K=V.ce.size();vector<u8>done(K,0);for(int s0=0;s0<K;s0++)if(!done[s0]){vector<int>o;int c=s0;do{o.push_back(c);done[c]=1;c=V.ce[c].nx;}while(c!=s0);int L=o.size();auto can=[&](int c){return V.ce[c].turn&&V.ce[c].l<=1;};
   double bb=1e18;vector<u8>bu;if(L==1){V.u[s0]=can(s0);continue;}
   for(int f=0;f<=can(o[0]);f++){vector<array<double,2>>D(L);vector<array<int,2>>P(L);D[0]={1e18,1e18};V.u[o[0]]=f;D[0][f]=inside_(V,o[0])-EPS*f;
     for(int i=1;i<L;i++)for(int y=0;y<2;y++){D[i][y]=1e18;if(y&&!can(o[i]))continue;V.u[o[i]]=y;double in=inside_(V,o[i])-EPS*y;for(int x=0;x<2;x++){if(D[i-1][x]>1e17)continue;V.u[o[i-1]]=x;double q=D[i-1][x]+joint(V,o[i-1])+in;if(q<D[i][y]-1e-12){D[i][y]=q;P[i][y]=x;}}}
     V.u[o[0]]=f;for(int y=0;y<2;y++)if(D[L-1][y]<1e17){V.u[o[L-1]]=y;if(L>1)V.u[o[0]]=f;double q=D[L-1][y]+joint(V,o[L-1]);if(q<bb-1e-12){bb=q;bu.assign(L,0);int z=y;for(int i=L-1;i>=0;i--){bu[i]=z;if(i)z=P[i][z];}}}}
   for(int i=0;i<L;i++)V.u[o[i]]=bu[i];}
 return total(V);}
int TBAD=0,WORSE=0;int STRICT=getenv("STRICT")!=0;
int PAT=getenv("PAT")?atoi(getenv("PAT")):0;
void patview(View&V){if(!PAT){ruleview(V);return;}int K=V.ce.size();for(int c=0;c<K;c++){auto&x=V.ce[c];V.u[c]=0;if(!x.turn||x.l>1)continue;int t=tv(V,x.in,x.out);bool g=1;for(int q:{x.pv,x.nx}){auto&z=V.ce[q];int T=z.in==(z.out^1)?2:tv(V,z.in,z.out);if(x.l==0){if(!((z.l==0&&T==0)||(PAT==2&&z.l==1&&T==t)))g=0;}else if(PAT==1||(z.l==0&&T==-t))g=0;}V.u[c]=g;}}
double stackview(View&V){patview(V);auto T=[&]{double r=0;for(size_t c=0;c<V.ce.size();c++)r+=inside_(V,c)+joint(V,c);return r;};double t0=T();
 // strands that turn together over one site: all sharp or all cut
 if(getenv("NOSTEP2"))return total(V);
 for(bool go=1;go;){go=0;for(auto&H:V.ch)for(auto&q:H.c){int a=q[0],b=q[1];auto&x=V.ce[a];auto&y=V.ce[b];if(!x.turn||!y.turn||V.u[a]==V.u[b])continue;if(!STRICT){int pt=H.e?y.in:(y.out^1),ht=H.e?y.out:(y.in^1);if(pt!=x.in||ht!=x.out)continue;}V.u[a]=V.u[b]=0;go=1;}}
 if(STRICT){double A_=T();for(auto&H:V.ch)A_+=chain(V,H);auto sv=V.u;fill(V.u.begin(),V.u.end(),0);double C_=total(V);if(A_>C_+1e-9)WORSE++;V.u=sv;}
 if(T()>t0+1e-9)TBAD++;return total(V);}
double stacked(){double r=0;View V;for(int A=0;A<3;A++){build(V,A);r+=stackview(V);}return r;}
double ruled(){if(getenv("STACK"))return stacked();double r=0;View V;for(int A=0;A<3;A++){build(V,A);r+=ruleview(V);}return r;}
// adversary: maximise hybrid - E/4. Cheap filter first: hybrid <= min(all cut, C/2).
#ifdef FILE_
int main(){char k[64];int a;static char w[4000];string L="ewnsud";setup(34,34,34);while(scanf("%63s %d %3999s",k,&a,w)==3){fill(m.begin(),m.end(),0);int n_=strlen(w);int p[3]={0,0,0},lo[3]={0,0,0},hi[3]={0,0,0};for(int i=0;i<n_;i++){int d=L.find(w[i]);for(int q=0;q<3;q++){p[q]+=VX[d][q];lo[q]=min(lo[q],p[q]);hi[q]=max(hi[q],p[q]);}}
  if(hi[0]-lo[0]>31||hi[1]-lo[1]>31||hi[2]-lo[2]>31){printf("%s big\n",k);continue;}bool u=0;for(int i=0;i<n_;i++)if((L.find(w[i])^1)==L.find(w[(i+2)%n_]))u=1;if(u)continue;walk(2,2,2,w,n_);R r=eval();double x=ruled(),h=hybrid();printf("%s %d %d %d %.4f %.4f %.4f\n",k,a,r.E,r.C,r.T+r.F,x,h);}}
#elif defined ONE
int main(int ac,char**av){int a=atoi(av[1]),b=atoi(av[2]),c=atoi(av[3]);setup(a,b,c);for(int i=4;i+1<ac;i+=2){int s=atoi(av[i]);walk(s/(b*c),s/c%b,s%c,av[i+1],strlen(av[i+1]));}R r=eval();double q1,q2;hybrid(&q1,&q2);printf("old F+T %.3f, all cut %.3f, all sharp %.3f (C/2 %.1f) | E %d hybrid %.3f rule %.3f allowed %.3f\n",r.T+r.F,q1,q2,r.C/2.,r.E,hybrid(),ruled(),r.E/4.);}
#else
int main(int ac,char**av){EPS=atof(av[3]);BEST=ac>4;int seed=atoi(av[1]);double secs=atof(av[2]);mt19937_64 g(seed);auto U=[&]{return uniform_real_distribution<>(0,1)(g);};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long tot=0,hev=0;int runs=0;double B=-9;string bs;
 while(el()<secs){runs++;int dm[3];for(int&d:dm)d=3+g()%(runs%3?2:3);bool sd=runs%8==0;if(sd){dm[0]=3;dm[1]=dm[2]=6;}setup(dm[0],dm[1],dm[2]);
  if(sd){for(int j=0;j<3;j++)for(int k=0;k<3;k++)walk(0,2*j,2*k,"e",3);for(int k=0;k<3;k++)walk(2*k,0,2*k+1,"eenn",12);for(int j=0;j<3;j++)walk(2*j+1,2*j+1,0,"eeuu",12);}
  double mu=.04*U(),t1=el(),dur=min(secs-t1,7+6*U()),rb=-9;R cur=eval();
  auto val=[&](R&r){if(r.E){hev++;r.G=(BEST?hybrid():ruled())-r.E/4.;}};val(cur);
  auto sc=[&](const R&r,double pen){return r.G+mu*r.E-pen*r.bad;};vector<pair<int,u8>>un;
  for(;;){double f=(el()-t1)/dur;if(f>=1)break;double T=.5*pow(.06,f),pen=.15+1.2*f;for(int it=0;it<50;it++){tot++;un.clear();
    auto tog=[&](int v,int d){int w=nb[v][d];un.push_back({v,m[v]});m[v]^=1<<d;un.push_back({w,m[w]});m[w]^=1<<(d^1);};int v=g()%n,a=g()%3,b=(a+1+g()%2)%3;double u=U();
    if(u<.03){int w=v;for(int i=0;i<N[a];i++){int x=nb[w][2*a];tog(w,2*a);w=x;}}else{int h=1+(u<.3)+(u<.1);vector<pair<int,int>>e;int w=v;for(int i=0;i<h;i++){e.push_back({w,2*a});w=nb[w][2*a];}e.push_back({w,2*b});w=nb[w][2*b];for(int i=0;i<h;i++){w=nb[w][2*a+1];e.push_back({w,2*a});}e.push_back({v,2*b});for(auto&q:e)tog(q.first,q.second);}
    bool ok=1;for(auto&q:un){int c=__builtin_popcount(m[q.first]);if(c!=0&&c!=2){ok=0;break;}}
    R nw=cur;if(ok){nw=eval();double lu=log(U())*T;{if(BEST&&nw.E){nw.G=min(nw.T+nw.F,nw.C/2.)-nw.E/4.;if(sc(nw,pen)-sc(cur,pen)<lu)ok=0;else{nw.G=min(nw.G,ruled()-nw.E/4.);if(sc(nw,pen)-sc(cur,pen)<lu)ok=0;}}if(ok){val(nw);ok=sc(nw,pen)-sc(cur,pen)>=lu;}}}
    if(ok){cur=nw;if(!cur.bad&&cur.E){double q=cur.G/cur.E;rb=max(rb,q);if(q>B+1e-9){B=q;char b[300];sprintf(b,"torus %dx%dx%d E %d C %d cut %.2f hybrid excess %.3f per edge %.4f",N[0],N[1],N[2],cur.E,cur.C,cur.T+cur.F,cur.G,q);bs=b;for(size_t c=0;c+1<cs.size();c++){bs+=" "+to_string(seq[cs[c]])+" ";for(int i=cs[c];i<cs[c+1];i++)bs+="ewnsud"[dr[i]];}}}}
    else for(int i=un.size();i--;)m[un[i].first]=un[i].second;}}
  printf("%s %dx%dx%d best excess per edge %.4f\n",sd?"seeded":"empty ",N[0],N[1],N[2],rb);fflush(stdout);}
 printf("T changed %d, worse than all cut %d ; ",TBAD,WORSE);printf("seed %d runs %d moves %ld hybrid evals %ld best: %s\n",seed,runs,tot,hev,bs.c_str());}
#endif
