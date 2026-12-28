// Multiply three-term polynomials and sum signed rank-law atoms exactly.
// Input per batch: degree, atom count, then weight and three triples in
// constant, active-cold, live order (incoming live, newly active, carrier).
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
using Z = mpz_class;
using Triple = array<Z,3>;
using Poly = vector<Z>;
int indexOf(int n,int k){return n*(n+1)/2+k;}
void mul(Poly& v,int n,const Triple& x){
    for(int s=n;s>=0;--s)for(int k=s;k>=0;--k){
        auto& z=v[indexOf(s,k)];
        z*=x[0];
        if(s>k)mpz_addmul(z.get_mpz_t(),v[indexOf(s-1,k)].get_mpz_t(),x[1].get_mpz_t());
        if(k)mpz_addmul(z.get_mpz_t(),v[indexOf(s-1,k-1)].get_mpz_t(),x[2].get_mpz_t());
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n,r;
    while(cin>>n>>r){
        if(n<0||n>14||r<1)return 1;
        const int m=indexOf(n+2,0);
        vector<Poly> acc(indexOf(n+1,0),Poly(m));
        for(int z=0;z<r;++z){
            Z w;
            Triple x,y,c;
            cin>>w;
            for(auto a:{&x,&y,&c})for(auto& b:*a)cin>>b;
            if(!cin)return 2;
            Poly u(m);
            u[0]=w;
            mul(u,1,c);
            for(int l=0;l<=n;++l){
                if(l)mul(u,l+1,x);
                Poly v=u;
                for(int a=0;a<=n-l;++a){
                    if(a)mul(v,l+a+1,y);
                    auto& out=acc[indexOf(l+a,l)];
                    for(int j=0;j<indexOf(l+a+2,0);++j)out[j]+=v[j];
                }
            }
        }
        for(int l=0;l<=n;++l)for(int a=0;a<=n-l;++a){
            auto& v=acc[indexOf(l+a,l)];
            for(int s=0;s<=l+a+1;++s)for(int k=0;k<=s;++k){
                auto& q=v[indexOf(s,k)];
                if(q<0)return 3;
                if(q!=0)cout<<l<<' '<<a<<' '<<k<<' '<<s-k<<' '<<q<<'\n';
            }
        }
        cout<<"end\n"<<flush;
    }
}
