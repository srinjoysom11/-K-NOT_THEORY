// Large sets of shortest polygons of one knot, one word for each class (48 symmetries, direction, start point), and the exact Width-1 Band cost of all of them.
//   knot_sets NAME L0 OUTFILE SECONDS MAXCLASSES EX SEED WORD...
// 1. Closure: all square moves through lengths L0 and L0+2. 2. BFACF walks up to length L0+EX that come back to L0; new classes go to step 1.
// The closure through L0+2 gets at most half of the time, so that longer polygons are tested too.
// Every move keeps the polygon simple, so the knot type never changes. Stops at SECONDS or MAXCLASSES ("partial"), or when 3000 + 30*classes returns in a row found nothing new ("saturated": not a proof).
// Excess: sum = S - (3L/4 - 2); view = smallest BEST4 of the 3 views - (L/4 - 1). Only polygons without "a b -a" and "a b c -a -b" are counted there.
#define main main0
#include "enumerate_shortest.cpp"
#undef main
struct St2{long n=0,adm=0;map<int,long>s,v;int ms=-1<<30,mv=-1<<30,ls=1<<30;Word ws,wv,wl;
 bool add(MF&mf,const Word&w,int&e,int&o){n++;if(bad_wrap_spur_5box(w))return false;int L=w.size(),S=0,b=1<<30;for(int x=0;x<3;x++){auto p=band1_ax(mf,w,x);if(p.first<0)return false;S+=p.first;b=min(b,p.second);}adm++;e=S-12*L+32;o=b-L+4;s[e]++;v[o]++;if(e>ms)ms=e,ws=w;if(e<ls)ls=e,wl=w;if(o>mv)mv=o,wv=w;return true;}
 void out(const char*nm,const string&t){if(!adm){printf("%s %s n %ld admissible 0\n",t.c_str(),nm,n);return;}printf("%s %s n %ld admissible %ld | sum: smallest %.4f largest %.4f above0 %ld %s | view: largest %.4f above0 %ld %s\n",t.c_str(),nm,n,adm,ls/16.,ms/16.,[&]{long c=0;for(auto&q:s)c+=q.first>0?q.second:0;return c;}(),to_str(ws).c_str(),mv/4.,[&]{long c=0;for(auto&q:v)c+=q.first>0?q.second:0;return c;}(),to_str(wv).c_str());}};
int main(int c,char**a){if(c<9){fprintf(stderr,"usage\n");return 2;}syms();const char*nm=a[1];int L0=atoi(a[2]);double TL=atof(a[4]);size_t MC=atoll(a[5]);int EX=atoi(a[6]);mt19937_64 r(atoll(a[7])*7919+hash<string>{}(nm));
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 unordered_set<string>A,B;vector<string>VA;deque<string>QA,QB;string shorter;
 auto add=[&](const Word&v)->int{int n=v.size();if(n>L0+2||!is_simple_closed(v))return 0;string k=canon(v);if(n<L0){shorter=k;return 0;}if(n==L0){if(!A.insert(k).second)return 0;VA.push_back(k);QA.push_back(k);return 1;}if(B.size()<8*MC&&B.insert(k).second)QB.push_back(k);return 0;};
 for(int i=8;i<c;i++){Word w=parse_w(a[i]);if((int)w.size()!=L0||!is_simple_closed(w)){printf("BAD START %s\n",nm);return 1;}add(w);}
 auto nb=[&](const string&k){Word w(k.begin(),k.end());int n=w.size();for(int i=0;i<n;i++){int j=(i+1)%n,q=(i+2)%n;if(w[i]/2!=w[j]/2){Word v=w;swap(v[i],v[j]);add(v);if(n>L0&&w[q]==(w[i]^1)){Word u;for(int x=0;x<n;x++)if(x!=i&&x!=q)u.push_back(w[x]);add(u);}}
   if(n==L0)for(int b=0;b<6;b++)if(b/2!=w[i]/2){Word v;for(int x=0;x<n;x++){if(x==i){v.push_back(b);v.push_back(w[x]);v.push_back(b^1);}else v.push_back(w[x]);}add(v);}}};
 const char*st="partial";long ret=0,dry=0,byw=0;MF mf;map<int,St2>W;auto stop=[&]{return shorter.size()||A.size()>=MC||now()-t0>TL;};
 while(!stop()){
  bool cut=false;while(QA.size()||(QB.size()&&now()-t0<TL/2)){if(stop()){cut=true;break;}auto&Q=QA.size()?QA:QB;string k=Q.front();Q.pop_front();nb(k);}
  if(cut)break;
  string k=VA[r()%VA.size()];Word w(k.begin(),k.end());bool nw=false;static const double Z[4]={.03,.05,.08,.12};double z=Z[r()%4];
  for(long s=0;s<200000&&!nw;s++){int n=w.size(),i=r()%n,j=(i+1)%n,q=(i+2)%n;if(w[i]/2==w[j]/2&&r()%2)continue;Word v;int op=r()%3;
   if(op==0){if(w[i]/2==w[j]/2)continue;v=w;swap(v[i],v[j]);}
   else if(op==1){if(n+2>L0+EX||(r()>>11)*0x1p-53>4*z)continue;int b=r()%6;if(b/2==w[i]/2)continue;for(int x=0;x<n;x++){if(x==i){v.push_back(b);v.push_back(w[x]);v.push_back(b^1);}else v.push_back(w[x]);}}
   else{if(w[q]!=(w[i]^1)||w[i]/2==w[j]/2)continue;for(int x=0;x<n;x++)if(x!=i&&x!=q)v.push_back(w[x]);}
   if(!is_simple_closed(v))continue;w.swap(v);n=w.size();if(n<L0){shorter=string(w.begin(),w.end());break;}
   if(n>L0&&s%16==0){int e,o;W[n-L0].add(mf,w,e,o);}
   if(n==L0){ret++;if(add(w)){nw=true;dry=0;byw++;}else if(++dry>3000+30*(long)A.size())break;}
   if(s%1024==0&&stop())break;}
  if(dry>3000+30*(long)A.size()){st=QB.size()?"partial":"saturated";break;}}
 if(shorter.size()){printf("SHORTER %s %d %s\n",nm,L0,to_str(Word(shorter.begin(),shorter.end())).c_str());return 0;}
 St2 S0;long po=0;{ofstream D(a[3]);for(auto&k:A){Word w(k.begin(),k.end());int o,e,v;canon(w,&o);po+=o;if(S0.add(mf,w,e,v))D<<nm<<' '<<e/16.<<' '<<v/4.<<' '<<o<<' '<<to_str(w)<<'\n';else D<<nm<<" - - "<<o<<' '<<to_str(w)<<'\n';}}
 printf("SET %s L %d %s classes %zu polygons %ld walk returns %ld found by walks %ld L+2 classes %zu time %.0f\n",nm,L0,st,A.size(),po,ret,byw,B.size(),now()-t0);S0.out(nm,"L+0");
 for(auto&q:W)q.second.out(nm,"L+"+to_string(q.first));
 {St2 S2;double t=now();for(auto&k:B){if(now()-t>TL/4)break;int e,o;S2.add(mf,Word(k.begin(),k.end()),e,o);}S2.out(nm,"L+2closure");}
 printf("HS %s",nm);for(auto&q:S0.s)printf(" %.4f:%ld",q.first/16.,q.second);printf("\nHV %s",nm);for(auto&q:S0.v)printf(" %.4f:%ld",q.first/4.,q.second);puts("");}
