// Second check for the realizable cyclic triples with no ambiguous margins.
// Enumerate tables directly. Pair an axis by taking the smallest unused index.
// This file has no dependency on the main margin or graph procedures.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using K=uint64_t;
struct Shape{int h,w;};
vector<Shape> group[3];
map<K,bool> cache;
int H[11],W[11];
set<pair<K,K>> margins;
K examined;
bool solve(unsigned free,int* c){
    if(!free)return true;
    int a=__builtin_ctz(free);
    free^=1u<<a;
    for(unsigned mask=free;mask;mask&=mask-1){
        int b=__builtin_ctz(mask),d=b-a;
        if(!c[d])continue;
        --c[d];
        if(solve(free^(1u<<b),c))return true;
        ++c[d];
    }
    return false;
}
K key(const int* gaps){
    int c[22]={};K k=0;
    for(int i=0;i<11;++i)++c[gaps[i]];
    int tot=0,len=0;
    for(int j=21;j;--j)if(c[j]){
        len+=c[j];tot+=j*c[j];
        if(tot>len*(22-len))return 0;
        for(int i=0;i<c[j];++i)k=k*32+j;
    }
    auto it=cache.find(k);
    if(it!=cache.end())return it->second?k:0;
    bool ok=solve((1u<<22)-1,c);
    cache.emplace(k,ok);
    return ok?k:0;
}
int iend,jend;
void visit(int i,int start,int h,int w){
    if(h+11-i>121||w+11-i>121)return;
    if(i==11){
        if(h%2==0||w%2==0)return;
        ++examined;
        K x=key(H);if(!x)return;
        K y=key(W);if(!y)return;
        if(!margins.emplace(x,y).second)abort();
        return;
    }
    int g=(i<iend?0:(i<jend?1:2));
    for(int s=start;s<int(group[g].size());++s){
        auto shape=group[g][s];
        H[i]=shape.h;W[i]=shape.w;
        visit(i+1,i+1==iend||i+1==jend?0:s,h+H[i],w+W[i]);
    }
}
int main(){
    int T[3];
    while(cin>>T[0]>>T[1]>>T[2]){
        for(int i=0;i<3;i++){
            group[i].clear();
            for(int h=1;h<=21;h++)for(int w=1;w<=21;w++)
                if(h*w==T[i])group[i].push_back({h,w});
        }
        margins.clear();examined=0;
        for(iend=1;iend<10;++iend)for(jend=iend+1;jend<11;++jend)visit(0,0,0,0);
        if(margins.empty())abort();
        cout<<T[0]<<" "<<T[1]<<" "<<T[2]<<" "<<examined<<" "<<margins.size()<<endl;
    }
}
