// Independent profile and layout counts. Enumerate every perfect matching
// directly, then split each realized height multiset between two areas.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
#include <algorithm>
#include <unordered_map>
using namespace std;
using B=uint32_t;
using U=uint64_t;
using Wide=unsigned __int128;
int n,m;
U placeValue[18],fact[10],choose[10][10];
struct Axis {
    U count=0;
    B support=0;
    U permutations=1;
};
unordered_map<U,Axis> axes;
int first(B t){return __builtin_ctz(t);}
void enumerate(B vertices,U code){
    if(!vertices){++axes[code].count;return;}
    int i=first(vertices);
    vertices^=1u<<i;
    for(B t=vertices;t;t&=t-1){
        int j=first(t);
        enumerate(vertices^(1u<<j),code+placeValue[j-i]);
    }
}
U matrices[10];
Wide layouts[10];
int small[18],large[18];
void split(B t,U heights,U widths,int k,U ways){
    if(!t){
        if(!k||k==m)return;
        auto found=axes.find(widths);
        if(found==axes.end())return;
        auto& columns=found->second;
        ++matrices[k];
        layouts[k]+=Wide(ways)*columns.count*columns.permutations;
        return;
    }
    int h=first(t),r=heights/placeValue[h]%10;
    t&=t-1;
    for(int u=large[h]?0:r;u<=(small[h]?r:0);++u){
        U next=widths+u*placeValue[small[h]]+(r-u)*placeValue[large[h]];
        split(t,heights,next,k+u,ways*choose[r][u]);
    }
}
void digits(Wide x){
    if(x>=10)digits(x/10);
    cout<<int(x%10);
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    n=atoi(argv[1]);if(n<4||n>18||n%2)return 2;
    m=n/2;
    placeValue[1]=1;
    for(int i=2;i<n;i++)placeValue[i]=placeValue[i-1]*10;
    fact[0]=1;
    for(int i=1;i<=m;i++){
        fact[i]=fact[i-1]*i;
        for(int j=0;j<=i;j++)choose[i][j]=fact[i]/fact[j]/fact[i-j];
    }
    // A base-10 digit represents a multiplicity of at most nine.
    enumerate((1u<<n)-1,0);
    vector<pair<U,Axis>> list;
    U total=0,expected=1;
    for(auto& [key,v]:axes){
        for(int h=1;h<n;h++)if(int k=key/placeValue[h]%10){
            v.support|=1u<<h;v.permutations*=fact[k];
        }
        total+=v.count;list.push_back({key,v});
    }
    for(int i=1;i<n;i+=2)expected*=i;
    if(total!=expected)abort();
    map<int,B> areas;
    for(int i=1;i<n;i++)for(int j=1;j<n;j++)areas[i*j]|=1u<<i;
    for(auto [a,x]:areas)for(auto [b,y]:areas)if(a<b){
        for(int h=1;h<n;h++){
            small[h]=(x>>h&1)?a/h:0;
            large[h]=(y>>h&1)?b/h:0;
        }
        fill(matrices,matrices+m,0);fill(layouts,layouts+m,0);
        for(auto& [key,v]:list)if(!(v.support&~(x|y)))
            split(v.support,key,0,0,v.count);
        for(int k=1;k<m;k++)if(matrices[k]){
            cout<<n<<" "<<a<<" "<<b<<" "<<k<<" "<<matrices[k]<<" ";
            digits(layouts[k]);cout<<"\n";
        }
    }
    cerr<<"n="<<n<<" matchings="<<total<<" profiles="<<list.size()<<"\n";
    return 0;
}
