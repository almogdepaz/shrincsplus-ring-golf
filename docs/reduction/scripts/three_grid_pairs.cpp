// One pair of linear forms per rank-law atom. Accumulate all 16
// incoming and outgoing pending-mask pairs before testing positivity.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
using Vec=array<Z,4>;
using Poly=vector<Z>;
int offset(int s){return s*(s+1)*(s+2)/6;}
int pos(int s,int h,int k){return offset(s)+(s-h)*(s-h+1)/2+k;}
void add(Z& x,const Z& y,const Z& v){
    if(y!=0 && v!=0)mpz_addmul(x.get_mpz_t(),y.get_mpz_t(),v.get_mpz_t());
}
void mul(Poly& v,int n,const Vec& x,int mask){
 for(int s=n;s>=0;--s)
 for(int h=min(mask,s);h>=0;h--)
 for(int k=s-h;k>=0;--k){
   auto& z=v[pos(s,h,k)];
   z*=x[0];
   if(s>k+h)add(z,v[pos(s-1,h,k)],x[1]);
   if(k)add(z,v[pos(s-1,h,k-1)],x[2]);
   if(h)add(z,v[pos(s-1,h-1,k)],x[3]);
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int n,r,mask;
 while(cin>>n>>r>>mask){
    const int m=offset(n+1);
    vector<vector<Poly>> acc(16,vector<Poly>((n+1)*(n+1),Poly(m)));
    while(r--){
        Vec x,y;array<Z,16> coeff;
        for(auto& a:x)cin>>a;
        for(auto& a:y)cin>>a;
        for(auto& a:coeff)cin>>a;
        if(!cin)return 2;
        Poly u(m);
        u[0]=1;
        for(int l=0;l<=n;l++){
            if(l)mul(u,l,x,mask);
            Poly v=u;
            for(int a=0;a<=n-l;a++){
                if(a)mul(v,l+a,y,mask);
                for(int j=0;j<offset(l+a+1);j++)if(v[j]!=0){
                    for(int i=0;i<16;i++)if(coeff[i]!=0)
                        add(acc[i][l*(n+1)+a][j],v[j],coeff[i]);
                }
            }
        }
    }
    for(int i=0;i<16;i++)for(int l=0;l<=n;l++)for(int a=0;a<=n-l;a++)
    for(int s=0;s<=l+a;s++)for(int h=0;h<=s;h++)for(int k=0;k<=s-h;k++){
        auto& z=acc[i][l*(n+1)+a][pos(s,h,k)];
        if(z<0)return 3;
        if(z!=0)cout<<i<<' '<<l<<' '<<a<<' '<<k<<' '<<s-h-k<<' '<<h<<' '<<z<<'\n';
    }
    cout<<"end\n"<<flush;
 }
}
