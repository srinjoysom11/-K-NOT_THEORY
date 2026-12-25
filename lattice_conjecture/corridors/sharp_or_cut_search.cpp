#define LIB
#include "sharp_or_cut.cpp"
// adversary: maximise hybrid - E/4. Cheap filter first: hybrid <= min(all cut, C/2).
int main(int ac,char**av){int seed=atoi(av[1]);double secs=atof(av[2]);mt19937_64 g(seed);auto U=[&]{return uniform_real_distribution<>(0,1)(g);};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long tot=0,hev=0;int runs=0;double B=-9;string bs;
 while(el()<secs){runs++;int dm[3];for(int&d:dm)d=3+g()%(runs%2?2:4);bool sd=runs%4==0;if(sd){dm[0]=3;dm[1]=dm[2]=6;}setup(dm[0],dm[1],dm[2]);
  if(sd){for(int j=0;j<3;j++)for(int k=0;k<3;k++)walk(0,2*j,2*k,"e",3);for(int k=0;k<3;k++)walk(2*k,0,2*k+1,"eenn",12);for(int j=0;j<3;j++)walk(2*j+1,2*j+1,0,"eeuu",12);}
  double mu=.04*U(),t1=el(),dur=min(secs-t1,7+6*U()),rb=-9;R cur=eval();
  auto val=[&](R&r){double c=min(r.T+r.F,r.C/2.)-r.E/4.;r.G=c;if(r.E&&c>-.06*r.E-.5){hev++;r.G=min(c,hybrid()-r.E/4.);}};val(cur);
  auto sc=[&](const R&r,double pen){return r.G+mu*r.E-pen*r.bad;};vector<pair<int,u8>>un;
  for(;;){double f=(el()-t1)/dur;if(f>=1)break;double T=.5*pow(.06,f),pen=.15+1.2*f;for(int it=0;it<50;it++){tot++;un.clear();
    auto tog=[&](int v,int d){int w=nb[v][d];un.push_back({v,m[v]});m[v]^=1<<d;un.push_back({w,m[w]});m[w]^=1<<(d^1);};int v=g()%n,a=g()%3,b=(a+1+g()%2)%3;double u=U();
    if(u<.03){int w=v;for(int i=0;i<N[a];i++){int x=nb[w][2*a];tog(w,2*a);w=x;}}else{int h=1+(u<.3)+(u<.1);vector<pair<int,int>>e;int w=v;for(int i=0;i<h;i++){e.push_back({w,2*a});w=nb[w][2*a];}e.push_back({w,2*b});w=nb[w][2*b];for(int i=0;i<h;i++){w=nb[w][2*a+1];e.push_back({w,2*a});}e.push_back({v,2*b});for(auto&q:e)tog(q.first,q.second);}
    bool ok=1;for(auto&q:un){int c=__builtin_popcount(m[q.first]);if(c!=0&&c!=2){ok=0;break;}}
    R nw=cur;if(ok){nw=eval();double lu=log(U())*T;/* upper bound first */double ub=min(nw.T+nw.F,nw.C/2.)-nw.E/4.;nw.G=ub;if(sc(nw,pen)-sc(cur,pen)<lu)ok=0;else{val(nw);ok=sc(nw,pen)-sc(cur,pen)>=lu;}}
    if(ok){cur=nw;if(!cur.bad&&cur.E){double q=cur.G/cur.E;rb=max(rb,q);if(q>B+1e-9){B=q;char b[300];sprintf(b,"torus %dx%dx%d E %d C %d cut %.2f hybrid excess %.3f per edge %.4f",N[0],N[1],N[2],cur.E,cur.C,cur.T+cur.F,cur.G,q);bs=b;for(size_t c=0;c+1<cs.size();c++){bs+=" "+to_string(seq[cs[c]])+" ";for(int i=cs[c];i<cs[c+1];i++)bs+="ewnsud"[dr[i]];}}}}
    else for(int i=un.size();i--;)m[un[i].first]=un[i].second;}}
  printf("%s %dx%dx%d best excess per edge %.4f\n",sd?"seeded":"empty ",N[0],N[1],N[2],rb);fflush(stdout);}
 printf("seed %d runs %d moves %ld hybrid evals %ld best: %s\n",seed,runs,tot,hev,bs.c_str());}
