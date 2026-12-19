// Second enumeration of all ordered tables in the residual cases.
// Use the gap solver from margins.cpp. Enumerate multisets in lexicographic
// cell order without splitting on the three area counts.
#define main margins_main
#include "margins.cpp"
#undef main
#include <array>
#include <set>
using Bag = array<int,22>;
using Shapes = array<int,11>;
struct Cell {int a,b,mask;};
vector<Cell> cells;
Bag gaps;
Shapes pairs_;
map<Bag, Shapes> pooled;
map<pair<Bag,Bag>, Shapes> separate;
int count_,split_,mixed_;
void visit(int i,int start,int used){
    if(i==11){
        if(used!=7||!(H.sum&1)||!(W.sum&1)||!H.fits()||!W.fits())return;
        ++count_;
        Bag r{},c{},g=gaps;
        for(int j=0;j<22;++j)++(j%2?c:r)[g[j]];
        sort(g.begin(),g.end());
        auto s=pairs_;
        sort(s.begin(),s.end());
        if(separate.emplace(make_pair(r,c),s).first->second!=s)split_=1;
        if(pooled.emplace(g,s).first->second!=s)mixed_=1;
        return;
    }
    for(int j=start;j<int(cells.size());++j){
        auto [a,b,mask]=cells[j];
        if(H.sum+a>121||W.sum+b>121)continue;
        H.add(a);W.add(b);
        gaps[2*i]=a;gaps[2*i+1]=b;
        pairs_[i]=22*min(a,b)+max(a,b);
        visit(i+1,j,used|mask);
        H.pop(a);W.pop(b);
    }
}
int main(){
    n=22;m=11;
    int a,b,c;
    while(cin>>a>>b>>c){
        cells.clear();pooled.clear();separate.clear();
        count_=split_=mixed_=0;
        for(int h=1;h<n;++h)for(int w=1;w<n;++w){
            int p=h*w;
            if(p==a||p==b||p==c)cells.push_back({h,w,p==a?1:p==b?2:4});
        }
        visit(0,0,0);
        cout<<a<<" "<<b<<" "<<c<<" "<<count_<<" "<<separate.size()<<" "<<pooled.size()
            <<" "<<split_<<" "<<mixed_<<endl;
    }
}
