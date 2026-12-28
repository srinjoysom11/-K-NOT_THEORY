// All shortest polygons reachable from a start word by square moves through lengths L0 and L0+EXTRA (all 48 symmetries, both directions, all starts identified),
// and the exact Width-1 Band cost of every one that is admissible (no "a b -a", no "a b c -a -b").
//   enumerate_shortest NAME WORD EXTRA MAXSTATES [dump file]
// Counts: "classes" up to symmetry and direction; "polygons" = up to translation only, mirror images included.
#include "band_eval.h"
#include <unordered_set>
static vector<array<int,6>> SY;
static void syms(){int p[3]={0,1,2};do for(int s=0;s<8;s++){array<int,6>m;for(int a=0;a<3;a++)for(int b=0;b<2;b++)m[2*a+b]=2*p[a]+(b^((s>>a)&1));SY.push_back(m);}while(next_permutation(p,p+3));}
static string least(const string&s){int n=s.size(),i=0,j=1,k=0;while(i<n&&j<n&&k<n){char a=s[(i+k)%n],b=s[(j+k)%n];if(a==b){k++;continue;}if(a>b)i+=k+1;else j+=k+1;if(i==j)j++;k=0;}int m=min(i,j);return s.substr(m)+s.substr(0,m);}
// canonical word; orb = number of different polygons (up to translation) among the 48 images
static string canon(const Word&w,int*orb=0){int n=w.size();string best;set<string>O;string t(n,0),r(n,0);for(auto&m:SY){for(int i=0;i<n;i++){t[i]=m[w[i]];}for(int i=0;i<n;i++)r[i]=t[n-1-i]^1;string a=min(least(t),least(r));if(orb)O.insert(a);if(best.empty()||a<best)best=a;}if(orb)*orb=O.size();return best;}
int main(int c,char**a){syms();string nm=a[1];Word w0=parse_w(a[2]);int L0=w0.size(),mL=L0+atoi(a[3]);size_t MX=atoll(a[4]);
 unordered_set<string>S;deque<string>Q;auto add=[&](const Word&v){if(!is_simple_closed(v))return;string k=canon(v);if(S.insert(k).second)Q.push_back(k);};add(w0);bool full=true;size_t shorter=0;
 while(Q.size()){if(S.size()>MX){full=false;break;}string k=Q.front();Q.pop_front();Word w(k.begin(),k.end());int n=w.size();if(n<L0)shorter++;
  for(int i=0;i<n;i++){int j=(i+1)%n,q=(i+2)%n;if(w[i]/2!=w[j]/2){Word v=w;swap(v[i],v[j]);add(v);if(w[q]==(w[i]^1)){Word u;for(int x=0;x<n;x++)if(x!=i&&x!=q)u.push_back(w[x]);add(u);}}
   if(n+2<=mL)for(int b=0;b<6;b++)if(b/2!=w[i]/2){Word v;for(int x=0;x<n;x++){if(x==i){v.push_back(b);v.push_back(w[x]);v.push_back(b^1);}else v.push_back(w[x]);}add(v);}}}
 MF mf;map<int,pair<long,long>>H,HA;long cl=0,po=0,ca=0,pa=0,nv=0;int lo=1<<30,hi=-1<<30,bh=-1<<30;Word wl,wh,wb;ofstream D;if(c>5)D.open(a[5]);
 for(auto&k:S)if((int)k.size()==L0){Word w(k.begin(),k.end());int o;canon(w,&o);cl++;po+=o;bool ad=!bad_wrap_spur_5box(w);int s=0,b=1<<30;
  if(ad){ca++;pa+=o;bool ok=true;for(int x=0;x<3;x++){auto p=band1_ax(mf,w,x);if(p.first<0)ok=false;s+=p.first;b=min(b,p.second);}if(!ok){nv++;continue;}
   int e=s-12*L0+32;HA[e].first++;HA[e].second+=o;if(e<lo)lo=e,wl=w;if(e>hi)hi=e,wh=w;if(b-L0+4>bh)bh=b-L0+4,wb=w;if(c>5)D<<nm<<' '<<e/16.<<' '<<o<<' '<<to_str(w)<<'\n';}}
 printf("%s L %d search %s states %zu shorter %zu | all: classes %ld polygons %ld | admissible: classes %ld polygons %ld no value %ld\n",nm.c_str(),L0,full?"complete":"STOPPED AT LIMIT",S.size(),shorter,cl,po,ca,pa,nv);
 if(ca>nv){printf("  excess S-(3L/4-2): smallest %.4f %s\n  largest %.4f %s\n  one view, largest BEST4-(L/4-1): %.4f %s\n  excess: classes, polygons:",lo/16.,to_str(wl).c_str(),hi/16.,to_str(wh).c_str(),bh/4.,to_str(wb).c_str());for(auto&h:HA)printf(" | %.4f: %ld, %ld",h.first/16.,h.second.first,h.second.second);puts("");}
}
