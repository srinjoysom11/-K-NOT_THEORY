#include "W.hpp"
// same knot type (BFACF), return to length L0, minimise corners. excursion up to L0+slack
int cor(const Word&w){int c=0,n=w.size();for(int i=0;i<n;i++)c+=w[i]/2!=w[(i+n-1)%n]/2;return c;}
int main(int c,char**v){double T=atof(v[1]);string nm,s;int al;while(cin>>nm>>al>>s){Word w0=word(s),w=w0,b=w0;int L=w0.size(),bc=cor(w0);Walk W(7);W.cap=L+14;auto t0=chrono::steady_clock::now();uniform_real_distribution<double>u;double cur=bc+L;bool shorter=false;int best=bc+L;long it=0;
 while(true){if(!(++it%256)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T)break;Word x=w;if(!W.step(x))continue;double y=(double)cor(x)+x.size();if(y<=cur||u(W.g)<exp((cur-y)/1.0)){w=x;cur=y;if((int)w.size()<L)shorter=true;if((int)w.size()+cor(w)<best){best=w.size()+cor(w);b=w;}}}
 printf("%s %d %d %d %d %d %s\n",nm.c_str(),al,(int)b.size(),cor(b),best-6*al-6,shorter,str(b).c_str());fflush(stdout);}}
