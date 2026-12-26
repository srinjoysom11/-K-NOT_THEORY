#include "D.hpp"
int shorten(Word w,long steps,int s){Walk W(s);W.cap=w.size();size_t b=w.size();for(long i=0;i<steps;i++){W.step(w);if(w.size()<b){b=w.size();W.cap=b;}}return b;}
int main(int c,char**v){if(string(v[1])=="chk"){string s;Dg D;while(cin>>s){auto w=word(s);D.set(w);printf("%g %g %g\n",D.B(w,0)/8.,D.B(w,1)/8.,D.B(w,2)/8.);}return 0;}
 int L=atoi(v[1]);int seed=atoi(v[2]);double T=atof(v[3]);bool irr=atoi(v[4]);Walk W(seed);W.cap=L;Dg D;Word w=word(v[5]);for(int i=0;i<5000;i++)W.step(w);
 auto val=[&](const Word&x){double y=D.S(x)/8.-.75*x.size();int n=x.size(),u=0;for(int i=0;i<n;i++)u+=x[(i+2)%n]==(x[i]^1);return y-1.5*u;};
 double cur=val(w),best=-99;Word bw=w;uniform_real_distribution<double>U;auto t0=chrono::steady_clock::now();long it=0;double t=0;double bi=-99;Word bwi;
 for(;;it++){if(!(it&255)){t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(t>T)break;}double temp=.7*(1-t/T)+.12;Word x=w;int k=1+W.g()%3;bool ch=false;while(k--)ch|=W.step(x);if(!ch)continue;double y=val(x);if(y>=cur||U(W.g)<exp((y-cur)/temp)){w=x;cur=y;
   if(cur>best&&!hasU(w)){best=cur;bw=w;} if(irr&&cur>bi&&!hasU(w)&&shorten(w,3000,1)==(int)w.size()&&shorten(w,200000,2)==(int)w.size()){bi=cur;bwi=w;}}}
 printf("L=%d seed=%d best excess S-3L/4 = %.2f (len %zu) shortens to %d | irreducible best %.2f (len %zu) %s\n",L,seed,best,bw.size(),shorten(bw,2000000,3),bi,bwi.size(),str(irr?bwi:bw).c_str());}
