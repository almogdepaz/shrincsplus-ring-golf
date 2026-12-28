// Forward weights on censuses. All arithmetic is nonnegative and rounded down.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <limits>
#include <vector>
#pragma STDC FENV_ACCESS ON
using namespace std;
constexpr int R=12;
int id(int k,int a,int x,int y,int z){
    return (((k*R+a)*R+x)*R+y)*R+z;
}
struct Row {int k,a,d; double rank;};
struct Shift {int delta,h; double fee;};
double choose[16][16],fac[16],mult[2][16][5][16];
int main(){
    static_assert(numeric_limits<double>::is_iec559);
    if(fesetround(FE_DOWNWARD))return 1;
    int n;
    if(!(cin>>n)||n<1||n>=R)return 2;
    for(int i=0;i<=15;i++){
        choose[i][0]=1; fac[i]=i?fac[i-1]*i:1;
        for(int j=1;j<=i;j++)choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    for(int last=0;last<2;last++)for(int e=0;e<=n;e++)
    for(int m=0;m<=4;m++)for(int h=0;h<=n;h++)
        for(int r=0;r<=min(m,h);r++)
            mult[last][e][m][h]+=ldexp(choose[m][r]*choose[e][h-r],-9*h+last*(h-r));
    // Inputs are integer significands and binary exponents.
    auto number=[](){
        long long sig;int exp;
        cin>>sig>>exp;
        return ldexp(double(sig),exp);
    };
    vector<Row> row[3][R];
    for(int w=0;w<3;w++){
        int count;cin>>count;
        while(count--){
            int i,k,a,d;cin>>i>>k>>a>>d;
            row[w][i].push_back({k,a,d,number()});
        }
    }
    double terminal[R][R]={};
    for(int i=0;i<=n;i++)for(int h=0;h<=n-i;h++)terminal[i][h]=number();
    int b0,count;
    while(cin>>b0>>count){
        vector<double> W(R*R*R*R*R),out(W.size());
        while(count--){
            int k,a,x,y,z;cin>>k>>a>>x>>y>>z;
            W[id(k,a,x,y,z)]=number();
        }
        for(int b=b0;b<=32;b+=4){
            fill(out.begin(),out.end(),0);
            int last=b==32;
            for(int i=0;i<=n;i++)
            for(int A=0;A<=(last?0:n-i);A++)
            for(int B=0;B<=n-i-A;B++)
            for(int C=0;C<=(b>=28?0:n-i-A-B);C++)
            for(int D=0;D<=(b>=24?0:n-i-A-B-C);D++){
                vector<Shift> shifts;
                for(int j=0;j<=B;j++)for(int u=0;u<=C;u++)for(int v=0;v<=D;v++){
                    int h=j+u+v;
                    double w=fac[h]*choose[B][j]*choose[C][u]*choose[D][v];
                    for(int l=0;l<v;l++)w/=3;
                    shifts.push_back({id(0,0,A+last*(B-j),last?0:B-j,C+D-u-v),h,w});
                }
                double sum=0;
                for(auto [k,a,d,rank]:row[last?2:b==4?0:1][i]){
                    int e=k+a-i;
                    double best=numeric_limits<double>::infinity();
                    for(int m=0;m<=d;m++){
                        double pay=0;
                        auto p=W.data()+id(k,a+m,0,0,0);
                        for(auto [delta,h,w]:shifts)
                            if(h<=e+m)pay+=p[delta]*w*mult[last][e][m][h];
                        best=min(best,pay);
                        if(!best)break;
                    }
                    sum+=best*rank;
                }
                out[id(i,A,B,C,D)]=sum;
            }
            W.swap(out);
        }
        double sum=0;
        for(int i=0;i<=n;i++)for(int h=0;h<=n-i;h++)sum+=W[id(i,0,h,0,0)]*terminal[i][h];
        int exp=0;
        double sig=frexp(sum,&exp);
        cout<<static_cast<long long>(ldexp(sig,53))<<" "<<exp-53<<endl;
    }
}
