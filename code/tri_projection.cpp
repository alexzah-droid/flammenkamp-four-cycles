// For each unordered area triple, find one table with both margins realizable.
// Only the first witness is recorded. No lines are checked here.
#define main margins_main
#include "margins.cpp"
#undef main
#include <array>
#include <tuple>
#include <limits>
struct Area {
    int value;
    Group dims;
    int least[13][4];
    int minimum;
    void prepare(int a,const Group& g){
        value=a;dims=g;
        sort(dims.begin(),dims.end(),[](Shape l,Shape r){
            return make_pair(l.h+l.w,l.h)<make_pair(r.h+r.w,r.h);
        });
        minimum=dims[0].h+dims[0].w;
        for(auto& row:least)fill(row,row+4,9999);
        least[0][0]=0;
        for(int k=1;k<=m;++k)for(auto [h,w]:dims)for(int mask=0;mask<4;++mask){
            int rest=mask^((h%2)*2+(w%2));
            least[k][mask]=min(least[k][mask],h+w+least[k-1][rest]);
        }
    }
};
const Area* groups[3];
int label[12],minH[13],minW[13],minCost[13][4],span,par;
Shape path[12];
uint64_t nodes;
bool find_table(int t,int pos){
    ++nodes;
    if(H.sum+minH[t]>m*m||W.sum+minW[t]>m*m)return false;
    int parities=par^((H.sum%2)*2+(W.sum%2));
    if(H.sum+W.sum+minCost[t][parities]>span)return false;
    if(t==m)return H.fits()&&W.fits();
    const auto& g=groups[label[t]]->dims;
    for(int k=pos;k<int(g.size());++k){
        auto [h,w]=g[k];
        if(H.sum+W.sum+h+w+minH[t+1]+minW[t+1]>span)break;
        H.add(h);W.add(w);path[t]=g[k];
        bool ok=find_table(t+1,(t+1<m&&label[t]==label[t+1])?k:0);
        H.pop(h);W.pop(w);
        if(ok)return true;
    }
    return false;
}
bool try_sizes(int i,int j,int k){
    const auto& A=*groups[0];const auto& B=*groups[1];const auto& C=*groups[2];
    if(i*A.minimum+j*B.minimum+k*C.minimum>span)return false;
    bool ok=false;
    for(int x=0;x<4;++x)for(int y=0;y<4;++y)
        if(A.least[i][x]+B.least[j][y]+C.least[k][par^x^y]<=span)ok=true;
    if(!ok)return false;
    // Recompute parity costs for every suffix of the area sequence.
    for(int t=0;t<m;++t)label[t]=t<i?0:(t<i+j?1:2);
    minH[m]=minW[m]=minCost[m][0]=0;
    for(int l=1;l<4;++l)minCost[m][l]=9999;
    for(int t=m-1;t>=0;--t){
        const auto& g=*groups[label[t]];
        minH[t]=minW[t]=9999;
        for(int l=0;l<4;++l)minCost[t][l]=9999;
        for(auto [h,w]:g.dims){
            minH[t]=min(minH[t],minH[t+1]+h);
            minW[t]=min(minW[t],minW[t+1]+w);
            for(int u=0;u<4;++u){
                int v=u^((h%2)*2+(w%2));
                minCost[t][u]=min(minCost[t][u],minCost[t+1][v]+h+w);
            }
        }
    }
    return find_table(0,0);
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    n=atoi(argv[1]);m=n/2;
    if(n%2||n<6||n>22)return 2;
    span=2*m*m;par=(m%2)*3;
    map<int,Group> gs;
    for(int h=1;h<n;++h)for(int w=1;w<n;++w)gs[h*w].push_back({h,w});
    map<int,Area> sets;
    for(auto& [a,g]:gs)sets[a].prepare(a,g);
    uint64_t count=0,passed=0;
    for(auto& [a,A]:sets){
        for(auto& [b,B]:sets)if(a<b)for(auto& [c,C]:sets)if(b<c){
            ++count;
            groups[0]=&A;groups[1]=&B;groups[2]=&C;
            // Put the costliest area first, then try the smallest multiplicity.
            sort(groups,groups+3,[](auto x,auto y){
                return make_pair(x->minimum,x->value)>make_pair(y->minimum,y->value);
            });
            bool ok=false;
            for(int i=1;i<=m-2&&!ok;++i)for(int j=1;j<=m-i-1&&!ok;++j)
                ok=try_sizes(i,j,m-i-j);
            if(!ok)continue;
            ++passed;
            cout<<a<<" "<<b<<" "<<c;
            // A height and the index 0,1,2 of its area recover the width.
            for(int t=0;t<m;++t){
                auto [h,w]=path[t];
                cout<<" "<<(3*(h-1)+(h*w==a?0:h*w==b?1:2));
            }
            cout<<"\n";
        }
        cout.flush();
    }
    cerr<<"n="<<n<<" checked="<<count<<" realizable="<<passed<<" nodes="<<nodes
        <<" profiles="<<memo.size()<<endl;
}
