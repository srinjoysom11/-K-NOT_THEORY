// Search on polygons of real knots for S > 3L/4 - 2 (S = sum of MEAN4 over the 3 views).
// Only square moves that keep the polygon simple, so the knot type never changes.
//   MODE max: largest S. MODE min: smallest S. MODE updown: STEPS steps upwards, then STEPS steps downwards from there (is a bad polygon stuck?).
//   In mode min and updown the K line gives the smallest excess (of the way down); updown also prints "U name L excess word", the top.
//   band_search eval FILE                                   -> name L 16*S1 16*S2 16*S3 4*B1 4*B2 4*B3
//   band_search run FILE FROM TO EXTRA STEPS T0 T1 SEED MODE -> knots FROM..TO-1 (line numbers), length <= stored length + EXTRA
// Output of run: "K name L0 bestExcess bestL word", "V ..." for every new record above 0, "N name L0 excess at each length", "B name bestOneViewExcess L word".
#include "band_eval.h"
struct Val{int s16,b4;bool ok;};
static Val val(MF&mf,const Word&w){Val v{0,1<<30,true};for(int a=0;a<3;a++){auto p=band1_ax(mf,w,a);if(p.first<0)return{0,0,false};v.s16+=p.first;v.b4=min(v.b4,p.second);}return v;}
// one random square move; false if impossible or not simple
static bool sq(mt19937_64&r,Word&w,int maxL){int n=w.size(),i=r()%n,j=(i+1)%n,k=(i+2)%n;Word v=w;int op=r()%4;
 if(op<2){if(w[i]/2==w[j]/2)return false;swap(v[i],v[j]);}
 else if(op==2){if(n+2>maxL)return false;int b=r()%6;if(b/2==w[i]/2)return false;v.clear();for(int q=0;q<n;q++){if(q==i){v.push_back(b);v.push_back(w[q]);v.push_back(b^1);}else v.push_back(w[q]);}}
 else{if(w[k]!=(w[i]^1)||w[i]/2==w[j]/2)return false;v.clear();for(int q=0;q<n;q++)if(q!=i&&q!=k)v.push_back(w[q]);}
 if(!is_simple_closed(v))return false;w.swap(v);return true;}
int main(int c,char**a){
 string mode=a[1];ifstream f(a[2]);if(!f){fprintf(stderr,"cannot open %s\n",a[2]);return 2;}
 vector<pair<string,Word>>P;string l;while(getline(f,l)){istringstream s(l);string n,x,y;s>>n;while(s>>x)y=x;if(y.size())P.push_back({n,parse_w(y)});}
 MF mf;
 if(mode=="eval"){for(auto&p:P){printf("%s %zu",p.first.c_str(),p.second.size());int b[3];for(int x=0;x<3;x++){auto q=band1_ax(mf,p.second,x);printf(" %d",q.first);b[x]=q.second;}printf(" %d %d %d\n",b[0],b[1],b[2]);}return 0;}
 int A=atoi(a[3]),B=min<int>(atoi(a[4]),P.size()),EX=atoi(a[5]);long ST=atol(a[6]);double T0=atof(a[7]),T1=atof(a[8]);unsigned long long seed=atoll(a[9]);string MO=c>10?a[10]:"max";if(MO!="max"&&MO!="min"&&MO!="updown"){fprintf(stderr,"bad mode\n");return 2;}
 for(int id=A;id<B;id++){mt19937_64 r(seed*1000003ULL+id);Word w=P[id].second;int L0=w.size(),mL=L0+EX;const char*nm=P[id].first.c_str();
  if(bad_wrap_spur_5box(w)||!is_simple_closed(w)){printf("SKIP %s start not admissible\n",nm);continue;}
  Val v=val(mf,w);if(!v.ok){printf("SKIP %s no value\n",nm);continue;}
  auto ex=[](const Val&v,int L){return v.s16-12*L+32;};int cur=ex(v,L0),best=-1<<30,bb=-1<<30;Word bw,bv;map<int,int>pl;long nev=0;int sg=MO=="min"?-1:1;
  auto rec=[&](int e,const Val&v){int L=w.size();if(!pl.count(L)||sg*pl[L]<sg*e)pl[L]=e;if(sg*e>best){best=sg*e;bw=w;if(e>0&&sg>0)printf("V %s %d %.4f %s\n",nm,L,e/16.,to_str(w).c_str());}
   int o=v.b4-L+4;if(o>bb){bb=o;bv=w;}};
  rec(cur,v);
  for(int ph=0;ph<(MO=="updown"?2:1);ph++){if(ph){printf("U %s %zu %.4f %s\n",nm,bw.size(),best/16.,to_str(bw).c_str());w=bw;sg=-1;best=-1<<30;pl.clear();cur=ex(val(mf,w),w.size());rec(cur,val(mf,w));}
  for(long st=0;st<ST;st++){double T=T0*pow(T1/T0,double(st)/ST);Word o=w;int k=1+r()%8,d=0;for(int q=0;q<40&&(d<k||bad_wrap_spur_5box(w))&&d<16;q++)d+=sq(r,w,mL);
   if(!d||w==o||bad_wrap_spur_5box(w)){w=o;continue;}
   Val u=val(mf,w);nev++;if(!u.ok){w=o;continue;}int e=ex(u,w.size());rec(e,u);
   if(sg*e>=sg*cur||exp(sg*(e-cur)/16./T)>(r()>>11)*0x1p-53)cur=e;else w=o;}}
  printf("K %s %d %.4f %zu %s evals %ld\nN %s %d",nm,L0,sg*best/16.,bw.size(),to_str(bw).c_str(),nev,nm,L0);for(auto&q:pl)printf(" %d:%.4f",q.first,q.second/16.);
  printf("\nB %s %.4f %zu %s\n",nm,bb/4.,bv.size(),to_str(bv).c_str());fflush(stdout);}
}
