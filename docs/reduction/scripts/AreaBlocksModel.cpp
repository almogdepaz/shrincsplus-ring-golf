// Area model with a block bound (see docs/reduction/AreaBlocks2752.md).
// This is the private tree's forced_tilt.cpp (the area model behind pack_join_incomp.py) with one
// addition: after the exact pass it runs, for each block of D starts [y0, y0+D), one pass whose
// interval weights are those of an area of length L+D-1 at start y0, and reads the side at every
// start of the block from that pass.
// Arguments: p start last z maxL extra firstGeneration cap price exponent D
// Output per length L: L, exact sum, block sum, block/exact.  With D = 1 the block sum equals the
// exact one, and the exact column is the output of forced_tilt.cpp.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
using namespace std;
using R=double;
constexpr int N=2048, W=2049;
struct Interval {int a,b,lo,hi,j; R weight;};
struct Arc{int parent,vertex,marker;};
int main(int argc,char**argv){
 R p=atof(argv[1]); int start=atoi(argv[2]),last=atoi(argv[3]);R z=atof(argv[4]),price=atof(argv[9]),ex=atof(argv[10]);int maxL=atoi(argv[5]);int extra=atoi(argv[6]);
 vector<Interval> M;
 for(int j=argc>7?atoi(argv[7]):0;j<11;j++)for(int k=0;k<=(1<<j);k++){
  int u=N>>(j+1),lo=(2*k-1)*u,hi=(2*k+1)*u,d=min(k,1024-k);
  R prior=j==10&&d<512?ldexp(1.,-1-(d?32-__builtin_clz(d):0)):0;
  R cap=atof(argv[8]);
  R edge=j<10&&(k==0||k==(1<<j))?max(1.,cap/u):1.;
  M.push_back({max(0,lo),min(N,hi),lo,hi,j,(p+min(prior,1./cap))*edge});
 }
 for(int L=1;L<=maxL;L++){
  int J=1;while(J<extra&&L*(1<<(J+1))<=1024)++J;
  R scale=1,bonus[11],endbonus[11];
  for(int j=0;j<J;j++){
   R a=expm1(z/(1<<j)),b=expm1(z/(2<<j));
   R premium=1+price*pow((1<<j)-1,ex);a*=premium;b*=premium;
   scale*=pow(1+p*a,(L<<j)-1)*pow(1+p*b,2);
   bonus[j]=a/(1+p*a); endbonus[j]=b/(1+p*b);
  }
  // state [r,l] stores prefix sum over previous right ends through l
  vector<int> first(N+1,N+5),offset(N+1),end(N+1);
  vector<vector<int>> incoming(N+1);
  for(int i=0;i<(int)M.size();i++){
    auto [a,b,lo,hi,j,v]=M[i];
    if(b==N)continue;
    first[b]=min(first[b],max(0,a-L)); incoming[b].push_back(i);
  }
  first[0]=0; offset[0]=0; end[0]=1;
  vector<Arc> arcs;
  vector<int> stop(N+1);
  for(int b=1;b<N;b++){
    first[b]=min(first[b],b);
    offset[b]=end[b-1]-first[b];end[b]=offset[b]+b;
    for(int i:incoming[b]){
      int a=M[i].a;
      if(a<=L)arcs.push_back({0,offset[b],i});
      for(int r=max(1,a-L);r<b;r++){
        int z=min(a-L-1,r-1);
        if(z>=first[r])arcs.push_back({offset[r]+z,offset[b]+r,i});
      }
    }
    stop[b]=arcs.size();
  }
  vector<R> weight(M.size()),v(end[N-1]),P(N),bmax(M.size(),0.),Q(N);
  auto bestAtL=[&](int y,int i,int LL)->R{
   int A[11];for(int j=0;j<J;j++)A[j]=((y<<j)+1024)%W;
   auto t=M[i]; R best=0;
   for(int j=0;j<J;j++){
      int len=(t.hi-t.lo)<<j;
      int b=(t.lo*(1<<j)-A[j]+W*1024)%W;
      int slots=(LL<<j)+1,full=len/W,rem=len%W;
      int s=(b<slots?min(slots-b,rem):0)+min(slots,max(0,b+rem-W))+full*slots;
      if(!s)continue;
      int ends=((W-b)%W<rem)+((slots-1+W-b)%W<rem)+2*full;
      best+=((s-ends)*bonus[j]+ends*endbonus[j])/len;
   }
   return best;};
  auto bestAt=[&](int y,int i)->R{return bestAtL(y,i,L);};
  int D=atoi(argv[11]);
  // exact pass
  auto run=[&](auto wfun,int ylo,int yhi,vector<R>&out){
   P[0]=1; v[0]=1;
   for(int y=1;y<=yhi;y++){
    for(int i=0;i<(int)M.size();i++)weight[i]=M[i].weight*(1+wfun(y,i));
    fill(v.begin()+1,v.begin()+end[y],0);
    int n=0;
    for(int i=1;i<=y;i++){
     while(n<stop[i]){auto a=arcs[n++];v[a.vertex]+=v[a.parent]*weight[a.marker];}
     for(int j=end[i-1]+1;j<end[i];j++)v[j]+=v[j-1];
    }
    if(y>=ylo)out[y]=end[y]>end[y-1]?v[end[y]-1]:0;
   }
  };
  Q.assign(N,0);Q[0]=1;
  run([&](int y,int i){return bestAt(y,i);},1,N-L,Q);
  // block pass: constant weights per block = max over the block
  P.assign(N,0); vector<R> Pb(N,0); Pb[0]=1;
  for(int y0=1;y0<=N-L;y0+=D){
   int y1=min(N-L,y0+D-1);
   for(int i=0;i<(int)M.size();i++)bmax[i]=bestAtL(y0,i,L+(y1-y0));
   // one DP with fixed weights gives P at every y; keep y0..y1
   for(int i=0;i<(int)M.size();i++)weight[i]=M[i].weight*(1+bmax[i]);
   fill(v.begin()+1,v.begin()+end[y1],0);
   v[0]=1;
   int n=0;
   for(int i=1;i<=y1;i++){
     while(n<stop[i]){auto a=arcs[n++];v[a.vertex]+=v[a.parent]*weight[a.marker];}
     for(int j=end[i-1]+1;j<end[i];j++)v[j]+=v[j-1];
     if(i>=y0)Pb[i]=end[i]>end[i-1]?v[end[i]-1]:0;
   }
  }
  P=Pb;
  R sum=0,sm=0;for(int y=0;y<=N-L;y++){sum+=Q[y]*Q[N-L-y];sm+=P[y]*P[N-L-y];}
  printf("%d %.13g %.13g %.6g\n",L,sum*scale*exp(-z*L),sm*scale*exp(-z*L),sm/sum);fflush(stdout);
 }
}
