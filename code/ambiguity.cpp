// Given all possible signed table differences, try every common remainder.
// A witness records both multisets of ordered shapes. No line test here.
#define main margins_main
#include "margins.cpp"
#undef main
#include <array>
using Triple=array<int,3>;
struct Option{int h,w,bit;};
vector<Option> options;
vector<Shape> common;
uint64_t nodes;
bool complete(int k,int pos,int need){
    ++nodes;
    if(H.sum+k>m*m||W.sum+k>m*m||__builtin_popcount(need)>k)return false;
    if(!k)return !(((H.sum^m)|(W.sum^m))&1) && H.fits()&&W.fits();
    for(int idx=pos;idx<int(options.size());++idx){
        auto [h,w,bit]=options[idx];
        H.add(h);W.add(w);
        bool works=complete(k-1,idx,need&~bit);
        H.pop(h);W.pop(w);
        if(works){common.push_back({h,w});return true;}
    }
    return false;
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    n=atoi(argv[1]);m=n/2;
    if(n%2||n<6||n>22)return 2;
    Triple areas;
    int count;
    while(cin>>areas[0]>>areas[1]>>areas[2]>>count){
        options.clear();
        for(int t=0;t<3;++t)for(int h=1;h<n;++h)
            if(!(areas[t]%h)&&areas[t]/h<n)options.push_back({h,areas[t]/h,1<<t});
        bool done[2]={};
        nodes=0;
        for(int num=0;num<count;++num){
            int mode,k;
            if(!(cin>>mode>>k)||k<2||k>m||mode<0||mode>1)return 3;
            vector<Shape> sets[2];
            int need=0;
            for(auto& v:sets){
                int used=0;
                for(int i=0;i<k;++i){
                    int h,w;
                    if(!(cin>>h>>w)||h<1||w<1||h>=n||w>=n)return 4;
                    v.push_back({h,w});
                    for(int t=0;t<3;++t)if(h*w==areas[t])used|=1<<t;
                }
                need|=7^used;
            }
            if(done[mode])continue;
            for(auto [h,w]:sets[0]){H.add(h);W.add(w);}
            common.clear();
            if(complete(m-k,0,need)){
                done[mode]=true;
                cout<<"witness "<<mode;
                for(auto& v:sets){
                    for(auto [h,w]:v)cout<<" "<<h<<","<<w;
                    for(auto [h,w]:common)cout<<" "<<h<<","<<w;
                }
                cout<<"\n";
            }
            for(auto [h,w]:sets[0]){H.pop(h);W.pop(w);}
            if(H.gaps||W.gaps||H.sum||W.sum)abort();
        }
        cout<<n<<" "<<areas[0]<<" "<<areas[1]<<" "<<areas[2]<<" "<<count<<" "<<nodes<<" "<<done[0]<<" "<<done[1]<<endl;
    }
}
