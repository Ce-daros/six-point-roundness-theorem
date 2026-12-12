// Computer-assisted four-point bound. See PROOF.md for the invariants.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <omp.h>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int bits = 56;
constexpr I S = I(1)<<bits, cap = 60*S;
struct Split {};
I ceilDiv(W a,I b){return (a+b-1)/b;}
I nearest(W a){return (a+S/2)>>bits;}  // C++20 rounds right shift toward -infinity
I isqrt(W a){
 if(a==0)return 0;
 I x=8*S;
 for(;;){
  I y=(x+a/x)/2;
  if(y>=x)return x;
  x=y;
 }
}
// Coefficients in 2^-56 units, on [-1,1]^5. Each norm is at most cap.
struct T {
 I c,l[5],q[15],r;
 T()=default;
 T(int a):c(a*S),l{},q{},r(0){}
 I L()const{I s=0;for(I x:l)s+=abs(x);return s;}
 I Q()const{I s=0;for(I x:q)s+=abs(x);return s;}
 I tail()const{return L()+Q()+r;}
 I norm()const{return abs(c)+tail();}
 I hi()const{return c+tail();}
 I lo()const{return c-tail();}
};
T raw(I c,I r=0){T a(0);a.c=c;a.r=r;return a;}
T operator+(const T&a,const T&b){
 T z;
 z.c=a.c+b.c;
 for(int i=0;i<5;i++)z.l[i]=a.l[i]+b.l[i];
 for(int i=0;i<15;i++)z.q[i]=a.q[i]+b.q[i];
 z.r=a.r+b.r;
 if(z.norm()>cap)throw Split{};
 return z;
}
T operator-(T a){
 a.c=-a.c;
 for(I&x:a.l)x=-x;
 for(I&x:a.q)x=-x;
 return a;
}
T operator-(const T&a,const T&b){return a+(-b);}
T scale(I a,T b){
 if(W(abs(a))*b.norm()>W(cap-32)*S)throw Split{};
 b.c=nearest(W(a)*b.c);
 for(I&x:b.l)x=nearest(W(a)*x);
 for(I&x:b.q)x=nearest(W(a)*x);
 b.r=ceilDiv(W(abs(a))*b.r,S)+11;
 return b;
}
T operator*(int a,T b){
 if(W(abs(a))*b.norm()>cap)throw Split{};
 b.c*=a;
 for(I&x:b.l)x*=a;
 for(I&x:b.q)x*=a;
 b.r*=abs(a);
 return b;
}
T operator*(const T&a,const T&b){
 T z;
 I la=a.L(),lb=b.L(),qa=a.Q(),qb=b.Q();
 I na=abs(a.c)+la+qa+a.r,nb=abs(b.c)+lb+qb+b.r;
 if(W(na)*nb>W(cap-32)*S)throw Split{};
 W rem=W(abs(a.c))*b.r+W(abs(b.c))*a.r+W(la)*(qb+b.r)+W(lb)*(qa+a.r)
       +W(qa+a.r)*(qb+b.r);
 z.r=ceilDiv(rem,S)+11;
 z.c=nearest(W(a.c)*b.c);
 for(int i=0;i<5;i++)z.l[i]=nearest(W(a.l[i])*b.c+W(b.l[i])*a.c);
 int k=0;
 for(int i=0;i<5;i++)for(int j=i;j<5;j++,k++)
  z.q[k]=nearest(W(a.q[k])*b.c+W(b.q[k])*a.c+W(a.l[i])*b.l[j]+(i==j?0:W(a.l[j])*b.l[i]));
 return z;
}
T sq(const T&v){return v*v;}
// Only the final residual matters, so the trial polynomial can be rounded freely.
T inverse(T a){
 if(a.lo()<=0 || a.c<S)throw Split{};
 I h=W(S)*S/a.c;
 T b=a;b.c=0;b=scale(-h,b);
 T z=scale(h,1+b+sq(b));
 z.r=0;
 W num=W((1-z*a).norm())*S;
 if(num>W(cap-z.norm())*a.lo())throw Split{};
 z.r=ceilDiv(num,a.lo());
 return z;
}
thread_local bool localMode=false;
T root(T a){
 if(a.c>S/64 && a.tail()<a.c-a.c/5){
  I h=isqrt(W(a.c)*S);
  T b=a;b.c=0;
  b=scale(W(S)*S/a.c,b);
  T z=scale(h,1+scale(S/2,b)-scale(S/8,sq(b)));
  z.r=0;
  I m=z.lo();
  W num=W((sq(z)-a).norm())*S;
  if(m>0 && num<=W(m)*min(m,cap-z.norm())){
   z.r=ceilDiv(num,m);
   return z;
  }
 }
 if(localMode || a.hi()<0)throw Split{};
 I low=isqrt(W(max(I(0),a.lo()))*S);
 I high=isqrt(W(a.hi())*S)+1;
 return raw((low+high)/2,(high-low+1)/2);
}
// All g, f and h polynomials in SOSCert6to4 are divided by 1024.
T coef(int a,T v){return scale(a*(S/1024),v);}
T constant(int a){return raw(a*(S/1024));}
struct Pair { T g[3],h[2]; };
Pair third(const T&t,const T&t2,const T&x,const T&y,const T&D){
 T s=x+y, p=x*y, x2=sq(x), y2=sq(y), s2=x2+y2,s3=x2*x+y2*y,sp=s*p,p2=sq(p),d=sq(D),sd=s*d;
 return {{(constant(205)+coef(168,t)-coef(270,s)-coef(500,p)+coef(457,(t*s))+coef(47,t2))*D,
          (constant(49)+coef(21,t)-coef(295,s)+coef(500,p)+coef(334,(t*s))+coef(88,t2))*D,
          (constant(111)+coef(500,t)-coef(167,s)+coef(32,p)-coef(333,(t*s))+coef(342,t2))*D},
         {coef(136,s2)+coef(108,s3)-coef(69,sp)+coef(500,d)-coef(206,p2)+coef(179,sd)+
           t*(coef(11,s)-coef(30,s2)+coef(181,p)+coef(38,d)+coef(24,s3))+t2*(-coef(133,s2)+coef(120,p)),
          coef(45,s2)+coef(39,s3)+coef(27,sp)+coef(12,d)-coef(1,p2)+coef(108,sd)+
           t*(-coef(81,s)+coef(277,s2)+coef(188,p)-coef(497,d)-coef(110,s3))+t2*(-coef(149,s2)-coef(500,p))}};
}
T contribution(const T&t,const T&x,const T&y,const T&u,const T&v,const T&d,const T&e){
 T t2=sq(t),t3=t*t2;
 Pair a=third(t,t2,x,y,d), b=third(t,t2,u,v,e);
 T f=constant(-1056)-coef(56,t)+coef(921,t2)-coef(79,t3),g=constant(-36)-coef(12,t)-coef(12,t2)-coef(36,t3);
 auto odd=[&](int i){return 4*sq(a.g[i]+b.g[i])-2*sq(a.g[i]-b.g[i]);};
 auto sym=[&](int i,const T&F){return sq(F+2*(a.h[i]+b.h[i]))-2*sq(a.h[i]-b.h[i]);};
 return raw(93340072300819,1)*(odd(0))+raw(10502543057902,1)*(odd(1))+
        raw(5849522411078,1)*(odd(2))+raw(163107065958245,1)*(sym(0,f))+
        raw(47097735055819,1)*(sym(1,g));
}
struct Box{I a[5],h[5];};
struct V{T x,y,z;};
V operator-(const V&a,const V&b){return {a.x-b.x,a.y-b.y,a.z-b.z};}
T face(const V&a,const V&b,const V&c){
 V u=b-a,v=c-a;
 return root(sq(u.y*v.z-u.z*v.y)+sq(u.z*v.x-u.x*v.z)+sq(u.x*v.y-u.y*v.x));
}
// Hints for Protect4.Midpoint.evaluate. A hint never substitutes for a Lean proof.
using Tree = vector<uint8_t>;
thread_local uint8_t hint;
T accepted(uint8_t tag){hint=tag;return 1;}
T evaluate(const Box&box,bool local=false){
 hint=5;
 T vars[5];
 for(int i=0;i<5;i++){vars[i]=raw(box.a[i]);vars[i].l[i]=box.h[i];}
 auto&[u,v,t,s,w]=vars;
 T r=sq(u)+sq(v);
 if(!local && r.lo()>S)return accepted(8);
 if(!local && box.a[2]+box.h[2]<abs(box.a[3])-box.h[3])
  return accepted(box.a[3]>0?9:10);
 T h=inverse(1+r),x=2*u*h,y=2*v*h,k=2*h-1;
 T a=1-2*sq(k);
 auto cs=[](const T&z){T m=inverse(1+sq(z));return pair<T,T>{2*m-1,2*z*m};};
 auto [b,c]=cs(t);auto [d,e]=cs(s);auto [f,g]=cs(w);
 T X=-d*g,Y=d*f;
 T j=x*b, l=x*X+y*Y, m=k*c, o=k*e;
 T ac=j+m,bc=j-m,ad=l+o,bd=l-o,cd=b*X+c*e;
 if(!local){
  if((bc-a).hi()<0)return accepted(11);
  if((ad-a).hi()<0)return accepted(12);
  if((bd-a).hi()<0)return accepted(13);
  if((cd-a).hi()<0)return accepted(14);
 }
 T abc=-2*k*y*b, abd=2*k*(x*Y-y*X), base=y*(c*X-b*e)-x*c*Y;
 T acd=base+k*b*Y,bcd=base-k*b*Y;
 T P=raw(554494325270139,1)-
   (contribution(a,ac,bc,ad,bd,abc,abd)+contribution(ac,a,bc,ad,cd,-abc,acd)+
    contribution(ad,a,bd,ac,cd,-abd,-acd)+contribution(bc,a,ac,bd,cd,abc,bcd)+
    contribution(bd,a,ad,bc,cd,abd,-bcd)+contribution(cd,ac,ad,bc,bd,acd,bcd));
 I p=P.lo(),K=k.hi();
 if(!local && K>=0 && W(2)*K*K<=W(S)*S && p>0 &&
    W(100)*min(p,S/10)*isqrt(W(S)*S-W(K)*K)>W(K)*S)return accepted(7);
 V A{x,y,k},B{x,y,-k},C{b,0,c},D{X,Y,e};
 T N=2*k*(root(sq(b-x)+sq(y))+root(sq(X-x)+sq(Y-y)))+face(A,C,D)+face(B,C,D);
 if(!local && p>0 && k.lo()>0 && W(432)*(sq(k)*P).lo()>N.hi())return accepted(6);
 T det=2*k*((b-x)*Y+y*(X-b));
 if(N.lo()<=0){if(local)throw Split{};return -1;}
 return P*N*N*N-sq(det);
}


T calculate(const Box&b){
 try{return evaluate(b);}
 catch(Split&){return -1;}
}
long long counts[140]={};
int axis(const Box&b){
 int k=0;
 for(int i=1;i<5;i++)if(b.h[i]>b.h[k])k=i;
 return k;
}
Box child(Box b,int k,int dir){if(b.h[k]%2 || !b.h[k])abort(); b.h[k]/=2;b.a[k]+=dir*b.h[k];return b;}

constexpr I radius=S>>16;
bool isLocal(const Box&b){
 for(int i=0;i<4;i++)if(abs(b.a[i])+b.h[i]>radius)return false;
 return min(abs(b.a[4]),S-b.a[4])+b.h[4]<=radius;
}
struct Stat {long long count[140]={},leaves=0,local=0,fail=0;};
void visit(Box b,int depth,Stat&st,Tree* tree){
 st.count[depth]++;
 if(isLocal(b)){
  if(tree)tree->push_back(b.a[4]>S/2?16:15);
  st.local++;st.leaves++;return;
 }
 T z=calculate(b);
 if(z.lo()>0){if(tree)tree->push_back(hint);st.leaves++;return;}
 if(depth>=110 || (z.hi()<0 && z.c!=-S)){
  if(!st.fail++)printf("UNRESOLVED level %d %ld %ld %ld %ld %ld residual %ld +/- %ld\n",depth,b.a[0],b.a[1],b.a[2],b.a[3],b.a[4],z.c,z.tail());
  exit(1);
 }
 int k=axis(b);
 if(tree)tree->push_back(k);
 visit(child(b,k,-1),depth+1,st,tree);
 visit(child(b,k,1),depth+1,st,tree);
}
// The initial jobs are indexed with the first split in the least significant bit.
// Emit the full tree left-to-right, independently of the parallel schedule.
constexpr int init=16;
bool emit(FILE* fp,const vector<Tree>&trees,Box b,int level=0,int index=0){
 if(level==init){
  const auto& t=trees[index];
  return !t.empty() && fwrite(t.data(),1,t.size(),fp)==t.size();
 }
 int k=axis(b);
 return fputc(k,fp)!=EOF && emit(fp,trees,child(b,k,-1),level+1,index)
     && emit(fp,trees,child(b,k,1),level+1,index+(1<<level));
}
int main(int argc,char**argv){
 bool exporting=argc==3 && strcmp(argv[1],"--tree")==0;
 if(argc!=1 && !exporting){
  fprintf(stderr,"usage: %s [--tree new-file]\n",argv[0]);
  return 2;
 }
 setbuf(stdout,nullptr);
 for(int i:{0,1}){
   Box b{{0,0,0,0,i*S},{}};
   for(I&x:b.h)x=radius;
   localMode=true; T z=evaluate(b,true);localMode=false;
   printf("local %d %ld",i,z.r);
   for(I x:z.q)printf(" %ld",x);
   puts("");
 }
 const Box rootBox{{0,0,S/2,0,0},{S,S,S/2,S,S}};
 vector<Tree> trees(exporting?(1<<init):0);
 vector<int> indices;
 vector<Box> jobs;
 for(int idx=0;idx<(1<<init);idx++){
  Box b=rootBox;
  for(int j=0;j<init;j++)b=child(b,axis(b),(idx>>j)&1?1:-1);
  if(calculate(b).lo()<=0){jobs.push_back(b);indices.push_back(idx);}
  else if(exporting)trees[idx].push_back(hint);
 }
 double start=omp_get_wtime();
 long long done=0,local=0,fail=0,leaves=(1<<init)-jobs.size();
 printf("jobs %zu\n",jobs.size());
 #pragma omp parallel for schedule(dynamic)
 for(int j=0;j<(int)jobs.size();j++){
  Stat st;
  visit(jobs[j],init,st,exporting?&trees[indices[j]]:nullptr);
  #pragma omp critical
  {
   for(int i=0;i<140;i++)counts[i]+=st.count[i];
   local+=st.local;fail+=st.fail;leaves+=st.leaves;
   if(++done%100==0)printf("done %lld leaves %lld local %lld fail %lld time %.2f\n",done,leaves,local,fail,omp_get_wtime()-start);
  }
 }
 for(int i=0;i<140;i++)if(counts[i])printf("level %d nodes %lld\n",i,counts[i]);
 printf("DONE %lld leaves %lld local %lld fail %lld time %.2f\n",done,leaves,local,fail,omp_get_wtime()-start);
 if(exporting){
  FILE* fp=fopen(argv[2],"wbx");
  if(!fp){perror(argv[2]);return 2;}
  bool ok=emit(fp,trees,rootBox);
  if(fclose(fp)!=0 || !ok){fprintf(stderr,"tree write failed\n");return 2;}
 }
 return fail?1:0;
}
