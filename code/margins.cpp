// Enumerate multiplicities of ordered side pairs. For each marginal gap
// multiset, test whether an axis can be perfectly paired with precisely it.
#include <algorithm>
#include <map>
#include <vector>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <unordered_map>
using namespace std;

using Bits=uint32_t;
using Key=uint64_t;
struct Shape{int h,w;};
using Group=vector<Shape>;
int n,m;
unordered_map<Key,bool> memo;
int occ[25]{};
int first(Bits u){return __builtin_ctz(u);}

bool feasible(Bits remaining,Bits gaps,Bits reflected,int need){
    if(!remaining)return true;
    // A gap of multiplicity c needs at least c possible left endpoints.
    int v=-1,degree=100,demand=0;
    Bits opts=0;
    for(Bits t=gaps;t;){
        int d=31-__builtin_clz(t);t^=1u<<d;
        Bits starts=remaining&(remaining>>d);
        int count=__builtin_popcount(starts);
        if(count<occ[d])return false;
        if(occ[d]==1 && count<degree){
            degree=count;demand=d;opts=starts;
        }
    }
    int capacity=0;
    for(Bits t=remaining;t;){
        int i=first(t),j=31-__builtin_clz(t);
        capacity+=j-i;
        t^=(1u<<i)|(1u<<j);
    }
    if(capacity<need)return false;
    for(Bits t=remaining;t;t&=t-1){
        int i=first(t);
        Bits next=remaining & ((gaps<<i)|(reflected>>(n-1-i)));
        int count=__builtin_popcount(next);
        if(!count)return false;
        if(count<degree){degree=count;opts=next;v=i;demand=0;}
    }
    for(Bits t=opts;t;t&=t-1){
        int i=demand?first(t):v, j=demand?i+demand:first(t), d=abs(i-j);
        bool last=!--occ[d];
        bool ok=feasible(remaining^(1u<<i)^(1u<<j),last?gaps^(1u<<d):gaps,
                         last?reflected^(1u<<(n-1-d)):reflected,need-d);
        ++occ[d];
        if(ok)return true;
    }
    return false;
}
struct Profile {
    int c[25]{};
    int sum=0;
    Bits gaps=0;
    void add(int d){++c[d];sum+=d;gaps|=1u<<d;}
    void pop(int d){if(!--c[d])gaps^=1u<<d;sum-=d;}
    bool fits()const{
        int j=0,s=0;
        Key key=0;
        for(Bits u=gaps;u;){
            int d=31-__builtin_clz(u);
            u^=1u<<d;
            j+=c[d];s+=c[d]*d;
            if(s>j*(n-j))return false;
            for(int t=0;t<c[d];++t)key=key*32+d;
        }
        auto it=memo.find(key);
        if(it!=memo.end())return it->second;
        copy(c,c+n,occ);
        Bits rev=0;
        for(Bits t=gaps;t;t&=t-1)rev|=1u<<(n-1-first(t));
        bool ok=feasible((1u<<n)-1,gaps,rev,sum);
        memo.emplace(key,ok);
        return ok;
    }
} H,W;
uint64_t countTables[13],countBound[13];
void test(const Group& X,const Group& Y,int k,int t,int firstIdx){
    if(H.sum+(m-t)>m*m || W.sum+(m-t)>m*m)return;
    if(t==m){
        if(((H.sum^m)|(W.sum^m))&1)return;
        countBound[k]++;
        if(H.fits()&&W.fits())countTables[k]++;
        return;
    }
    const auto& g=t<k?X:Y;
    for(int i=firstIdx;i<int(g.size());i++){
        auto [h,w]=g[i];H.add(h);W.add(w);
        test(X,Y,k,t+1,t+1==k?0:i);
        H.pop(h);W.pop(w);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    n=atoi(argv[1]);m=n/2;
    if(n%2||n<4||n>24)return 2;
    map<int,Group> gs;
    for(int h=1;h<n;h++)for(int w=1;w<n;w++)gs[h*w].push_back({h,w});
    int pairs=0,triples=0,boxsum=0;uint64_t tables=0;
    for(auto& [a,X]:gs)for(auto& [b,Y]:gs)if(a<b){
        int minX=2*n,minY=2*n;
        for(auto s:X)minX=min(minX,s.h+s.w);
        for(auto s:Y)minY=min(minY,s.h+s.w);
        bool any=false;
        for(int k=1;k<m;k++){
            if(minX*k+minY*(m-k)>2*m*m)continue;
            countBound[k]=countTables[k]=0;
            test(X,Y,k,0,0);
            if(countBound[k])cout<<n<<" "<<a<<" "<<b<<" "<<k<<" "<<countBound[k]<<" "<<countTables[k]<<"\n";
            if(countTables[k]){any=true;triples++;tables+=countTables[k];}
            if(countBound[k])boxsum++;
        }
        pairs+=any;
    }
    cerr<<"n="<<n<<" axis_profiles="<<memo.size()<<" separate="<<boxsum
        <<" pairs="<<pairs<<" triples="<<triples<<" matrices="<<tables<<"\n";
    return 0;
}
