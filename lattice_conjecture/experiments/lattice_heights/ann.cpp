#include "W.hpp"
int main(int c,char**v){int L=atoi(v[1]);long seed=atol(v[2]);double T=atof(v[3]);ADJ=atoi(v[4]);string mode=v[5];Walk W(seed);W.cap=L;Word w=word(c>6?v[6]:"enws");
  for(int i=0;i<20000;i++)W.step(w);
  auto val=[&](const Word&x){int s[3],t=0,mn=1e9;for(int a=0;a<3;a++){s[a]=W4(x,a);if(s[a]<0)return -99.;t+=s[a];mn=min(mn,s[a]);} return mode=="sum"?t/4.-.75*x.size():3*(mn/4.-x.size()/4.)+.02*(t/4.-.75*x.size());};
  double cur=val(w),best=-99;Word bw=w;auto t0=chrono::steady_clock::now();long it=0;uniform_real_distribution<double>u;
  for(;;it++){double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(t>T)break;double temp=.6*(1-t/T)+.08;Word x=w;int k=1+W.g()%3;bool ch=false;while(k--)ch|=W.step(x);if(!ch||(int)x.size()<L-10&&x.size()<=w.size())continue;
    double y=val(x);if(y>=cur||u(W.g)<exp((y-cur)/temp)){w=x;cur=y;if(cur>best&&(int)x.size()>=L-10){best=cur;bw=w;}}}
  printf("L=%d best=%.3f len=%zu W4=%d,%d,%d it=%ld %s\n",L,best,bw.size(),W4(bw,0,3),W4(bw,1,3),W4(bw,2,3),it,str(bw).c_str());}
