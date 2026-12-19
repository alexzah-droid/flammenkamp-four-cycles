// Axis profiles for triples satisfying B^j=A^(j-i) C^i.
// Uses the same perfect pairing test as the two-area procedure.
#define main two_area_main
#include "margins.cpp"
#undef main
#include <numeric>
#include <set>
#include <array>

using Triple=array<int,3>;
const Group* types[3];
int costs[3],which[12],rest[13];
uint64_t separate,feasible_count;
void test3(int t,int firstIdx){
    if(H.sum+(m-t)>m*m || W.sum+(m-t)>m*m || H.sum+W.sum+rest[t]>2*m*m)return;
    if(t==m){
        if(((H.sum^m)|(W.sum^m))&1)return;
        ++separate;
        if(H.fits()&&W.fits())++feasible_count;
        return;
    }
    const auto& g=*types[which[t]];
    for(int i=firstIdx;i<int(g.size());++i){
        auto [h,w]=g[i];H.add(h);W.add(w);
        test3(t+1,t+1==m||which[t+1]!=which[t]?0:i);
        H.pop(h);W.pop(w);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    n=atoi(argv[1]);m=n/2;
    if(n%2||n<6||n>22)return 2;
    map<int,Group> gs;
    for(int h=1;h<n;h++)for(int w=1;w<n;w++)gs[h*w].push_back({h,w});
    int D=(n-1)*(n-1);
    set<Triple> cases;
    for(int p=2;p<n;++p)for(int q=1;q<p;++q)if(gcd(p,q)==1){
        int P=p,Q=q;
        for(int j=2;P*p<=D;++j){
            P*=p;Q*=q;
            int M=Q;
            for(int i=1;i<j;++i){
                M=M/q*p;
                if(gcd(i,j)!=1)continue;
                for(int t=1;t*P<=D;++t)if(gs.count(t*Q)&&gs.count(t*M)&&gs.count(t*P))
                    cases.insert({t*Q,t*M,t*P});
            }
        }
    }
    uint64_t total=0;
    for(auto T:cases){
        for(int k=0;k<3;++k){
            const auto& g=gs.at(T[k]);types[k]=&g;costs[k]=2*n;
            for(auto z:g)costs[k]=min(costs[k],z.h+z.w);
        }
        for(int i=1;i<m-1;++i)for(int j=1;i+j<m;++j){
            for(int t=0;t<m;++t)which[t]=t<i?0:(t<i+j?1:2);
            rest[m]=0;
            for(int t=m-1;t>=0;--t)rest[t]=costs[which[t]]+rest[t+1];
            separate=feasible_count=0;
            test3(0,0);
            total+=feasible_count;
            if(separate)cout<<n<<" "<<T[0]<<" "<<T[1]<<" "<<T[2]<<" "<<i<<" "<<j<<" "<<separate<<" "<<feasible_count<<"\n";
        }
    }
    cerr<<"n="<<n<<" triples="<<cases.size()<<" tables="<<total<<" profiles="<<memo.size()<<endl;
}
