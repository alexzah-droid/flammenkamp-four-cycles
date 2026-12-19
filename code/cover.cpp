// Independent exact-cover check. No use of the first program's symmetry reduction.
// Build: c++ -std=c++17 -O3 -march=native cover.cpp -o cover
// Run: ./cover 22  (both families), or ./cover 22 ratio (one family).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
struct Box { int a,b,c,d; array<int,4> pts; U endpoints; };
int n,N;
vector<vector<int>> collinear;

void make_table(){
    collinear.resize(N*N);
    for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){
        int dx=v/n-u/n,dy=v%n-u%n;
        if(!dx||!dy)continue; // the disjoint endpoint constraint handles these
        auto& q=collinear[u*N+v];
        for(int p=0;p<N;p++)
            if(p!=u && p!=v && dx*(p%n-u%n)==dy*(p/n-u/n))q.push_back(p);
        collinear[v*N+u]=q;
    }
}
inline void mark(U* p,int x){p[x>>6]|=1ULL<<(x&63);}
inline int low(U x){return __builtin_ctzll(x);}
struct Cover {
    const vector<Box>& B;
    int L;
    vector<U> incident, uses, forbidden, pool, storage;
    vector<int> idx;
    int stack[16];
    uint64_t states=0,answers=0;
    Cover(const vector<Box>& boxes):B(boxes),L((B.size()+63)/64),
        incident(2*n*L),uses(N*L),forbidden(B.size()*L),pool((n/2+1)*L),idx(N*N,-1) {}
    void prepare(){
        for(int i=0;i<(int)B.size();i++){
            for(U t=B[i].endpoints;t;t&=t-1)mark(&incident[low(t)*L],i);
            for(int p:B[i].pts)mark(&uses[p*L],i);
            mark(pool.data(),i);
        }
        for(int i=0;i<(int)B.size();i++){
            auto& box=B[i];
            U* bad=&forbidden[i*L];
            for(U t=box.endpoints;t;t&=t-1){
                auto* edge=&incident[low(t)*L];
                for(int l=0;l<L;l++)bad[l]|=edge[l];
            }
            // Two corners of i collinear with any point of j, and conversely.
            for(int z=0;z<2;z++){
                for(int p:collinear[box.pts[z]*N+box.pts[3-z]]){
                    auto* bits=&uses[p*L];
                    for(int l=0;l<L;l++){
                        bad[l]|=bits[l];
                        for(U t=bits[l];t;t&=t-1)
                            mark(&forbidden[(64*l+low(t))*L],i);
                    }
                }
            }
        }
        // Sparse table of lines that can meet a third box.
        for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){
            auto& line=collinear[u*N+v];
            if(line.empty())continue;
            int k=storage.size();
            storage.resize(k+L);
            for(int p:line)for(int l=0;l<L;l++)storage[k+l]|=uses[p*L+l];
            idx[u*N+v]=idx[v*N+u]=k;
        }
    }
    void dfs(int depth,U uncovered){
        states++;
        if(!uncovered){
            answers++;cout<<"solution";
            for(int j=0;j<depth;j++){
                auto& b=B[stack[j]];
                cout<<" "<<b.a<<","<<b.b<<","<<b.c<<","<<b.d;
            }
            cout<<"\n";return;
        }
        auto* allowed=&pool[depth*L];
        int best=1000000,pivot=-1;
        for(U t=uncovered;t;t&=t-1){
            auto* choices=&incident[low(t)*L];
            int count=0;
            for(int j=0;j<L;j++)count+=__builtin_popcountll(allowed[j]&choices[j]);
            if(!count)return;
            if(count<best){best=count;pivot=low(t);}
        }
        for(int l=0;l<L;l++)
        for(U t=allowed[l]&incident[pivot*L+l];t;t&=t-1){
            int i=l*64+low(t);
            U* child=allowed+L;
            auto* bad=&forbidden[i*L];
            for(int j=0;j<L;j++) child[j]=allowed[j]&~bad[j];
            // A transversal triple would have one point from each of three boxes.
            for(int u:B[i].pts)for(int k=0;k<depth;k++)for(int v:B[stack[k]].pts){
                int f=idx[u*N+v];
                if(f<0)continue;
                auto* remove=&storage[f];
                for(int j=0;j<L;j++)child[j]&=~remove[j];
            }
            stack[depth]=i;
            dfs(depth+1,uncovered^B[i].endpoints);
        }
    }
};
int main(int argc,char**argv){
    if(argc<2||argc>4)return 1;
    n=atoi(argv[1]);if(n<2||n>24||n%2)return 2;
    N=n*n;make_table();
    for(string kind:{"area","ratio"}){
        if(argc>2 && kind!=argv[2])continue;
        map<pair<int,int>,vector<Box>> groups;
        for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
        for(int c=0;c<n;c++)for(int d=c+1;d<n;d++){
            int h=b-a,w=d-c,g=gcd(h,w);
            auto key=kind=="area"?make_pair(h*w,0):make_pair(min(h,w)/g,max(h,w)/g);
            U ends=(1ULL<<a)|(1ULL<<b)|(1ULL<<(c+n))|(1ULL<<(d+n));
            groups[key].push_back({a,b,c,d,{a*n+c,a*n+d,b*n+c,b*n+d},ends});
        }
        for(auto& entry:groups){
            auto key=entry.first;
            if(argc==4 && key.second!=atoi(argv[3]))continue;
            Cover search(entry.second);
            search.prepare();
            search.dfs(0,(1ULL<<(2*n))-1);
            cout<<kind<<" "<<n<<" "<<key.first<<" "<<key.second<<" "<<entry.second.size()
                <<" "<<search.states<<" "<<search.answers<<endl;
        }
    }
    return 0;
}
