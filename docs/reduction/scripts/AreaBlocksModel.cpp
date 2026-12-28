// Area model with a block bound (see docs/reduction/AreaBlocks2752.md).
// This is the private tree's forced_tilt.cpp (the area model behind pack_join_incomp.py), with two
// additions:
//  - the sides are also built with the gaps of areaGenerated: gap L-1 for the left side and gap L
//    for the right one (forced_tilt.cpp uses gap L for both);
//  - for each block of D starts [y0, y1] (y1 = min(y0+D-1, 2048-L), so the last block is clipped),
//    one pass whose interval weights are those of an area of length L+y1-y0 at start y0, read at
//    every start of the block.
// Arguments: p start last z maxL extra firstGeneration cap price exponent D
// Output per length L: L, exact sum (gap L on both sides, as booked), block sum (gaps L-1 and L),
// block / exact, and exact with gaps L-1 and L / exact.  The exact column is the output of
// forced_tilt.cpp.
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
  struct Net{vector<int> offset,end,stop;vector<Arc> arcs;};
  auto mk=[&](int G){
  vector<int> first(N+1,N+5),offset(N+1),end(N+1);
  vector<vector<int>> incoming(N+1);
  for(int i=0;i<(int)M.size();i++){
    auto [a,b,lo,hi,j,v]=M[i];
    if(b==N)continue;
    first[b]=min(first[b],max(0,a-G)); incoming[b].push_back(i);
  }
  first[0]=0; offset[0]=0; end[0]=1;
  vector<Arc> arcs;
  vector<int> stop(N+1);
  for(int b=1;b<N;b++){
    first[b]=min(first[b],b);
    offset[b]=end[b-1]-first[b];end[b]=offset[b]+b;
    for(int i:incoming[b]){
      int a=M[i].a;
      if(a<=G)arcs.push_back({0,offset[b],i});
      for(int r=max(1,a-G);r<b;r++){
        int z=min(a-G-1,r-1);
        if(z>=first[r])arcs.push_back({offset[r]+z,offset[b]+r,i});
      }
    }
    stop[b]=arcs.size();
  }
  return Net{offset,end,stop,arcs};};
  Net nets[2]={mk(L-1),mk(L)};
  vector<R> weight(M.size()),bmax(M.size(),0.);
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
  auto exactP=[&](Net&nt){
   vector<R> out(N,0),v(nt.end[N-1]);out[0]=1;
   for(int y=1;y<=N-L;y++){
    for(int i=0;i<(int)M.size();i++)weight[i]=M[i].weight*(1+bestAt(y,i));
    fill(v.begin(),v.begin()+nt.end[y],0);v[0]=1;
    int n=0;
    for(int i=1;i<=y;i++){
     while(n<nt.stop[i]){auto a=nt.arcs[n++];v[a.vertex]+=v[a.parent]*weight[a.marker];}
     for(int j=nt.end[i-1]+1;j<nt.end[i];j++)v[j]+=v[j-1];
    }
    out[y]=nt.end[y]>nt.end[y-1]?v[nt.end[y]-1]:0;
   }
   return out;};
  auto blockP=[&](Net&nt){
   vector<R> out(N,0),v(nt.end[N-1]);out[0]=1;
   for(int y0=1;y0<=N-L;y0+=D){
    int y1=min(N-L,y0+D-1);
    for(int i=0;i<(int)M.size();i++)weight[i]=M[i].weight*(1+bestAtL(y0,i,L+(y1-y0)));
    fill(v.begin(),v.begin()+nt.end[y1],0);v[0]=1;
    int n=0;
    for(int i=1;i<=y1;i++){
     while(n<nt.stop[i]){auto a=nt.arcs[n++];v[a.vertex]+=v[a.parent]*weight[a.marker];}
     for(int j=nt.end[i-1]+1;j<nt.end[i];j++)v[j]+=v[j-1];
     if(i>=y0)out[i]=nt.end[i]>nt.end[i-1]?v[nt.end[i]-1]:0;
    }
   }
   return out;};
  auto Q=exactP(nets[1]);
  auto El=D==1?exactP(nets[0]):Q, Bl=blockP(nets[0]), Br=blockP(nets[1]);
  R sum=0,sm=0,sa=0;for(int y=0;y<=N-L;y++){sum+=Q[y]*Q[N-L-y];sm+=Bl[y]*Br[N-L-y];sa+=El[y]*Q[N-L-y];}
  printf("%d %.13g %.13g %.6g %.6g\n",L,sum*scale*exp(-z*L),sm*scale*exp(-z*L),sm/sum,sa/sum);fflush(stdout);
 }
}
