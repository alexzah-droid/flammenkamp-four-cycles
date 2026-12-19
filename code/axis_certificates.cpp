// Print one independently checkable perfect matching per gap profile on side 22.
// Each pair consists of two consecutive letters. A is index 0, V is index 21.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <string>
using namespace std;
using List=array<int,11>;
set<List> profiles;
int count_gap[22];
char cert[23]{};
bool search(unsigned available,int sum,int k){
    if(k==11)return true;
    int capacity=0;
    for(unsigned t=available;t;){
        int l=__builtin_ctz(t),r=31-__builtin_clz(t);
        capacity+=r-l;t^=(1u<<l)|(1u<<r);
    }
    if(capacity<sum)return false;
    int best=99,dist=-1;
    unsigned places=0;
    // At a gap with no surplus placements, its first placement is forced.
    // Avoid branching on repeated gaps in arbitrary order.
    for(int d=21;d>0;--d)if(count_gap[d]){
        unsigned possible=available&(available>>d);
        int k0=__builtin_popcount(possible);
        if(k0<count_gap[d])return false;
        if(k0==count_gap[d]){
            best=1;dist=d;places=possible&-possible;break;
        }
        if(count_gap[d]==1 && k0<best){best=k0;dist=d;places=possible;}
    }
    int a=__builtin_ctz(available);
    if(best>1){
        unsigned rest=0;
        for(int d=1;d+a<22;++d)if(count_gap[d])rest|=available&(1u<<(d+a));
        if(__builtin_popcount(rest)<best){dist=-1;places=rest;}
    }
    for(;places;places&=places-1){
        int pos=__builtin_ctz(places);
        int l=dist>0?pos:a,r=dist>0?pos+dist:pos;
        --count_gap[r-l];
        if(search(available^(1u<<l)^(1u<<r),sum-(r-l),k+1)){
            cert[2*k]=char('A'+l);cert[2*k+1]=char('A'+r);
            return true;
        }
        ++count_gap[r-l];
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int T[3];
    while(cin>>T[0]>>T[1]>>T[2]){
        List X,Y;
        for(int i=0;i<11;i++){
            int u;
            if(!(cin>>u)||u<0||u>=63)return 1;
            X[i]=1+u/3;Y[i]=T[u%3]/X[i];
            if(T[u%3]%X[i]||Y[i]>21||Y[i]<1)return 1;
        }
        sort(X.begin(),X.end());sort(Y.begin(),Y.end());
        profiles.insert(X);profiles.insert(Y);
    }
    for(const auto& P:profiles){
        int total=0;
        fill(count_gap,count_gap+22,0);
        for(int d:P){++count_gap[d];total+=d;}
        if(!search((1u<<22)-1,total,0))return 2;
        cout<<cert<<"\n";
    }
    cerr<<"certificates="<<profiles.size()<<endl;
}
