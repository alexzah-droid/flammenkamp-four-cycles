// Geometric search for two prescribed areas. Input lines: A B mask,
// where bit k of mask admits k occurrences of the smaller area A.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <tuple>
using namespace std;
using B=uint32_t;
using U=uint64_t;
inline int lo(B t){return __builtin_ctz(t);}
inline int pc(B t){return __builtin_popcount(t);}
constexpr int K=24;
using Grid=array<B,K>;
struct Box {
    int a,b,c,d,e;
    int score;
    auto key()const{return make_tuple(-max(b-a,d-c),b-a,c,d,a);}
};
struct Pair {
    int j,w,e;
    B starts;
};
struct Search {
    int n,m,N,area[2],pivot;
    B all,admit;
    vector<Grid> lines;
    vector<Box> boxes;
    int pts[2*K];
    Box path[K/2];
    Pair choices[K][2*K];
    int degree[K];
    B partners[K];
    U nodes=0,hits=0;
    Search(int n):n(n),m(n/2),N(n*n),all((1u<<n)-1),lines(N*N){
        for(int p=0;p<N;p++)for(int q=0;q<p;q++){
            int a=p/n,b=p%n,x=q/n,y=q%n;
            int dx=x-a,dy=y-b;
            if(!dx||!dy)continue;
            int g=gcd(dx,dy);dx/=g;dy/=g;
            auto& L=lines[p*N+q];
            for(int s:{1,-1})
                for(int i=a+s*dx,j=b+s*dy; i>=0&&i<n&&j>=0&&j<n;i+=s*dx,j+=s*dy)
                    if(i!=x)L[i]|=1u<<j;
            lines[q*N+p]=L;
        }
    }
    void addPair(int i,int j,int w,int e,B mask){
        choices[i][degree[i]++]={j,w,e,mask};
        partners[i]|=1u<<j;
    }
    void place(const Grid& g,B rows,B cols,int t,int used,int a,int b,int c,int d,int e){
        int p=a*n+c,q=a*n+d,r=b*n+c,s=b*n+d;
        const auto& d1=lines[p*N+s];
        const auto& d2=lines[q*N+r];
        for(int i=0;i<4*t;i++){
            int old=pts[i];
            if(((d1[old/n]|d2[old/n])>>(old%n))&1)return;
        }
        rows^=(1u<<a)|(1u<<b);
        cols^=(1u<<c)|(1u<<d);
        path[t]={a,b,c,d,e,0};
        ++nodes;
        if(!rows){
            hits++;
            cout<<"solution";
            for(int j=0;j<=t;j++){
                auto f=path[j];
                cout<<" "<<f.a<<","<<f.b<<","<<f.c<<","<<f.d;
            }
            cout<<"\n";
            return;
        }
        for(B u=rows;u;u&=u-1)if(!(partners[lo(u)]&rows))return;
        Grid next;
        for(int i=0;i<K;i++)next[i]=g[i]&cols&~(d1[i]|d2[i]);
        const auto *P=&lines[p*N],*Q=&lines[q*N],*R=&lines[r*N],*S=&lines[s*N];
        for(int j=0;j<4*t;j++){
            int z=pts[j];
            for(int i=0;i<K;i++)next[i]&=~(P[z][i]|Q[z][i]|R[z][i]|S[z][i]);
        }
        pts[4*t]=p;pts[4*t+1]=q;pts[4*t+2]=r;pts[4*t+3]=s;
        visit(next,rows,cols,t+1,used+(e==0));
    }
    void visit(const Grid& grid,B rows,B cols,int t,int used){
        B range=(1u<<(m-t))-1;
        B allow[2]={B(0)-bool((admit>>(used+1))&range),B(0)-bool((admit>>used)&range)};
        int best=100000,pivotRow=-1;
        B support=0;
        int options[K]={};
        for(B u=rows;u;u&=u-1){
            int i=lo(u);
            if(pc(grid[i])<2)return;
            for(int k=0;k<degree[i];++k){
                auto f=choices[i][k];
                if(!(u>>f.j&1u))continue;
                B common=grid[i]&grid[f.j];
                B start=common&(common>>f.w)&f.starts&allow[f.e];
                int cnt=pc(start);
                options[i]+=cnt;options[f.j]+=cnt;
                support|=start|(start<<f.w);
            }
            if(!options[i])return;
            if(options[i]<best){best=options[i];pivotRow=i;}
        }
        if(support!=cols)return;
        int i=pivotRow;
        for(int k=0;k<degree[i];++k){
            auto f=choices[i][k];
            if(!(rows>>f.j&1u))continue;
            B common=grid[i]&grid[f.j];
            for(B z=common&(common>>f.w)&f.starts&allow[f.e];z;z&=z-1){
                int c=lo(z);
                place(grid,rows,cols,t,used,min(i,f.j),max(i,f.j),c,c+f.w,f.e);
            }
        }
    }
    void run(){
        boxes.clear();nodes=hits=0;
        int cnt[K]={};
        for(int e=0;e<2;e++)for(int h=1;h<n;h++)if(area[e]%h==0&&area[e]/h<n){
            int w=area[e]/h;
            for(int a=0;a+h<n;a++)for(int c=0;c+w<n;c++){
                boxes.push_back({a,a+h,c,c+w,e,0});
                cnt[a]++;cnt[a+h]++;
            }
        }
        pivot=0;
        for(int i=1;i<m;i++)if(cnt[i]<=cnt[pivot])pivot=i;
        // Among the eight images, make the rectangle covering the chosen
        // row lexicographically first under key(). Ties are retained.
        vector<Box> anchors;
        for(auto& f:boxes)if(f.a==pivot||f.b==pivot)anchors.push_back(f);
        sort(anchors.begin(),anchors.end(),[](auto& x,auto& y){return x.key()<y.key();});
        for(int r=0;r<int(anchors.size());++r)anchors[r].score=r;
        for(auto& f:boxes){
            f.score=anchors.size();
            for(int u=0;u<8;u++){
                int a=u&1?f.c:f.a,b=u&1?f.d:f.b;
                int c=u&1?f.a:f.c,d=u&1?f.b:f.d;
                if(u&2){swap(a,b);a=n-1-a;b=n-1-b;}
                if(a!=pivot&&b!=pivot)continue;
                if(u&4){swap(c,d);c=n-1-c;d=n-1-d;}
                Box image{a,b,c,d,f.e,0};
                auto it=lower_bound(anchors.begin(),anchors.end(),image,
                    [](auto& x,auto& y){return x.key()<y.key();});
                if(it==anchors.end()||it->key()!=image.key())abort();
                f.score=min(f.score,it->score);
            }
        }
        int starts=0;
        Grid g;g.fill(all);
        for(auto& f:anchors){
            B masks[K][K][2]={};
            for(auto& b:boxes)if(b.score>=f.score)masks[b.a][b.b][b.e]|=1u<<b.c;
            if(!(masks[f.a][f.b][f.e]>>f.c&1u))continue;
            fill(degree,degree+n,0);fill(partners,partners+n,0);
            for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int e=0;e<2;e++)
                if(B z=masks[a][b][e]){
                    int w=area[e]/(b-a);
                    addPair(a,b,w,e,z);addPair(b,a,w,e,z);
                }
            ++starts;
            place(g,all,all,0,0,f.a,f.b,f.c,f.d,f.e);
        }
        cout<<n<<" "<<area[0]<<" "<<area[1]<<" "<<admit<<" "<<starts<<" "<<nodes<<" "<<hits<<endl;
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int n=atoi(argv[1]);if(n<4||n>K||n%2)return 2;
    Search solver(n);
    while(cin>>solver.area[0]>>solver.area[1]>>solver.admit){
        if(solver.area[0]<1||solver.area[1]<=solver.area[0]||solver.area[1]>(n-1)*(n-1)
            ||(solver.admit&1)||!(solver.admit)||solver.admit>=(1u<<(n/2)))return 3;
        solver.run();
    }
}
