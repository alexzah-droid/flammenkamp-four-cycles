// Geometric search for two or three prescribed areas on sides through 24.
// For two areas use A B mask (bit i means i rectangles of area A).
// For three use A B C mask_1 ... mask_{m-2}. Bit j in mask_i admits counts i,j,m-i-j.
// Build with -DFORCE_SCALAR to disable lane parallelism on any architecture.
#include <algorithm>
#include <array>
#if !defined(FORCE_SCALAR) && defined(__AVX512VPOPCNTDQ__) && defined(__AVX512F__) && defined(__AVX2__)
#define LANES
#include <immintrin.h>
#endif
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
using Grid=array<B,K+16>; // padding for partially filled lane blocks
using Line=array<B,K>;
struct Box {
    int a,b,c,d,e;
    int score;
    auto key()const{return make_tuple(-max(b-a,d-c),b-a,c,d,a);}
};
struct Pair {
    unsigned char j,w,e;
    B starts;
};
#ifdef LANES
struct Block{
    int first,second,tag,w;
    __m512i starts;
};
#endif
template<int D>
struct Search {
#ifdef LANES
    Block blocks[2*D*K];int nb;
    __m512i rotate[16];

#endif
    int n,m,N,area[D],pivot;
    B hist[13]{};
    B permitted[13][13][13][3]{};
    // At depth t, i and j are the current counts of the first two areas.
    void prepare(){
        for(int t=0;t<m;t++)for(int i=0;i<=t;i++)for(int j=0;i+j<=t;j++)
        for(int e=0;e<3;e++){
            B ok=0;
            for(int u=i+(e==0);u<m-1;++u)for(int v=j+(e==1);u+v<m;++v)
                if((hist[u]>>v&1u)&&m-u-v>=t-i-j+(e==2))ok=~B(0);
            permitted[t][i][j][e]=ok;
        }
    }
    B all,admit;
    vector<Line> lines;
    vector<uint16_t> ids;
    vector<Box> boxes;
    int pts[2*K];
    Grid marked{};
    Box path[K/2];
    Pair choices[K][D*K];
    int degree[K];
    B partners[K];
    U nodes=0,hits=0;
    Search(int n):n(n),m(n/2),N(n*n),all((1u<<n)-1),lines(1),ids(N*N){
        // Only nonaxial lines with three or more grid points matter.
        // Both endpoints are included. Their rows are already occupied.
        for(int p=0;p<N;p++)for(int q=p+1;q<N;q++){
            int a=p/n,b=p%n,x=q/n,y=q%n;
            int dx=x-a,dy=y-b;
            if(!dx||!dy||gcd(dx,dy)!=1)continue;
            if(a>=dx&&b>=dy&&b-dy<n)continue;
            if(x+dx>=n||y+dy<0||y+dy>=n)continue;
            unsigned id=lines.size();
            if(id>=65536)abort();
            lines.emplace_back();
            for(int i=a,j=b;i<n&&j>=0&&j<n;i+=dx,j+=dy){
                lines[id][i]|=1u<<j;
                int u=i*n+j;
                for(int t=i+dx,l=j+dy;t<n&&l>=0&&l<n;t+=dx,l+=dy){
                    int v=t*n+l;
                    ids[u*N+v]=ids[v*N+u]=id;
                }
            }
        }
        lines.shrink_to_fit();
#ifdef LANES
        for(int i=0;i<16;++i){
            int tmp[16];for(int j=0;j<16;++j)tmp[j]=(j+16-i)%16;
            rotate[i]=_mm512_loadu_si512(tmp);
        }
#endif
    }
    void addPair(int i,int j,int w,int e,B mask){
        choices[i][degree[i]++]={(unsigned char)j,(unsigned char)w,(unsigned char)e,mask};
        partners[i]|=1u<<j;
    }
    void place(const Grid& g,B rows,B cols,int t,int used,int a,int b,int c,int d,int e){
        int p=a*n+c,q=a*n+d,r=b*n+c,s=b*n+d;
        const auto& d1=lines[ids[p*N+s]];
        const auto& d2=lines[ids[q*N+r]];
        B bad=0;
        for(int i=0;i<K;i++)bad|=(d1[i]|d2[i])&marked[i];
        if(bad)return;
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
        Grid next{};
#ifdef LANES
        __m512i x=_mm512_loadu_si512(g.data()) & _mm512_set1_epi32(cols);
        __m256i y=_mm256_loadu_si256((const __m256i*)(g.data()+16)) & _mm256_set1_epi32(cols);
        const auto *P=&ids[p*N],*Q=&ids[q*N],*R=&ids[r*N],*S=&ids[s*N];
        auto remove=[&](const Line& line){
            x&=~_mm512_loadu_si512(line.data());
            y&=~_mm256_loadu_si256((const __m256i*)(line.data()+16));
        };
        remove(d1);remove(d2);
        for(int j=0;j<4*t;j++){
            int z=pts[j];
            remove(lines[P[z]]);remove(lines[Q[z]]);remove(lines[R[z]]);remove(lines[S[z]]);
        }
        _mm512_storeu_si512(next.data(),x);
        _mm256_storeu_si256((__m256i*)(next.data()+16),y);
#else
        for(int i=0;i<K;i++)next[i]=g[i]&cols&~(d1[i]|d2[i]);
        for(int j=0;j<4*t;j++){
            int z=pts[j];
            for(int corner:{p,q,r,s}){
                const auto& u=lines[ids[corner*N+z]];
                for(int i=0;i<K;i++)next[i]&=~u[i];
            }
        }
#endif
        next[a]=next[b]=0;
        marked[a]=marked[b]=(1u<<c)|(1u<<d);
        pts[4*t]=p;pts[4*t+1]=q;pts[4*t+2]=r;pts[4*t+3]=s;
        visit(next,rows,cols,t+1,used+(e==0)+(D==3&&e==1?16:0));
        marked[a]=marked[b]=0;
    }
    void visit(const Grid& grid,B rows,B cols,int t,int used){
        B allow[D];
        if constexpr(D==2){
            B range=(1u<<(m-t))-1;
            allow[0]=B(0)-bool((admit>>(used+1))&range);
            allow[1]=B(0)-bool((admit>>used)&range);
        }else for(int e=0;e<D;++e)allow[e]=permitted[t][used&15][used>>4][e];
#ifdef LANES
        __m512i support=_mm512_setzero_si512();
        __m512i counts[2]={support,support};
        // A block covers at most sixteen upper rows of an ordered shape.
        for(int k=0;k<nb;++k){
            const auto &f=blocks[k];
            if(!allow[f.tag])continue;
            __m512i common=_mm512_loadu_si512(grid.data()+f.first)&_mm512_loadu_si512(grid.data()+f.second);
            __m512i start=common&_mm512_srl_epi32(common,_mm_cvtsi32_si128(f.w))&f.starts;
            support|=start|_mm512_sll_epi32(start,_mm_cvtsi32_si128(f.w));
            __m512i cnt=_mm512_popcnt_epi32(start);
            // Translate the counts by the starting row of either endpoint.
            // Valid indices 0..15 and 16..23 occupy separate vectors.
            auto add=[&](int pos){
                int s=pos&15;
                __m512i shifted=_mm512_permutexvar_epi32(rotate[s],cnt);
                if(pos>=16)counts[1]+=shifted;
                else {
                    unsigned k=0xffffu<<s;
                    counts[0]=_mm512_mask_add_epi32(counts[0],k,counts[0],shifted);
                    counts[1]=_mm512_mask_add_epi32(counts[1],~k,counts[1],shifted);
                }
            };
            add(f.first);add(f.second);
        }
        if((B)_mm512_reduce_or_epi32(support)!=cols)return;
        __m512i big=_mm512_set1_epi32(65535);
        auto u=_mm512_mask_mov_epi32(big,rows,counts[0]),v=_mm512_mask_mov_epi32(big,rows>>16,counts[1]);
        int best=_mm512_reduce_min_epi32(_mm512_min_epi32(u,v));
        if(!best)return;
        auto val=_mm512_set1_epi32(best);
        int pivotRow=lo((B)_mm512_cmpeq_epi32_mask(u,val)|((B)_mm512_cmpeq_epi32_mask(v,val)<<16));
#else
        int best=100000,pivotRow=-1;
        B support=0;
        int options[K]={};
        for(B u=rows;u;u&=u-1){
            int i=lo(u);
            if(pc(grid[i])<2)return;
            for(int k=0;k<degree[i];++k){
                auto f=choices[i][k];
                if(f.j<i)continue;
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
#endif
        int i=pivotRow;
        for(int k=0;k<degree[i];++k){
            auto f=choices[i][k];
            if(!(rows>>f.j&1u))continue;
            B common=grid[i]&grid[f.j];
            for(B z=common&(common>>f.w)&f.starts&allow[f.e];z;z&=z-1){
                int c=lo(z);
                place(grid,rows,cols,t,used,min(i,int(f.j)),max(i,int(f.j)),c,c+f.w,f.e);
            }
        }
    }
    void run(){
        boxes.clear();nodes=hits=0;
        int cnt[K]={};
        for(int e=0;e<D;e++)for(int h=1;h<n;h++)if(area[e]%h==0&&area[e]/h<n){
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
            B masks[K][K][D]={};
            for(auto& b:boxes)if(b.score>=f.score)masks[b.a][b.b][b.e]|=1u<<b.c;
            if(!(masks[f.a][f.b][f.e]>>f.c&1u))continue;
            fill(degree,degree+n,0);fill(partners,partners+n,0);
            for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int e=0;e<D;e++)
                if(B z=masks[a][b][e]){
                    int w=area[e]/(b-a);
                    addPair(a,b,w,e,z);addPair(b,a,w,e,z);
                }
#ifdef LANES
            nb=0;
            for(int e=0;e<D;++e)for(int h=1;h<n;++h)if(area[e]%h==0&&area[e]/h<n){
                for(int pos=0;pos+h<n;pos+=16){
                    B tmp[16]={};B ok=0;
                    for(int j=0;j<16&&j+pos+h<n;++j)
                        ok|=tmp[j]=masks[pos+j][pos+j+h][e];
                    if(ok)blocks[nb++]={pos,pos+h,e,area[e]/h,_mm512_loadu_si512(tmp)};
                }
            }
#endif
            ++starts;
            place(g,all,all,0,0,f.a,f.b,f.c,f.d,f.e);
        }
        cout<<n;
        for(int e:area)cout<<" "<<e;
        if constexpr(D==2)cout<<" "<<admit;
        else for(int i=1;i<=m-2;++i)cout<<" "<<hist[i];
        cout<<" "<<starts<<" "<<nodes<<" "<<hits<<endl;
    }
};
template<int D> int solve(int n){
    Search<D> solver(n);
    while(cin>>solver.area[0]){
        for(int i=1;i<D;i++)if(!(cin>>solver.area[i])||solver.area[i]<=solver.area[i-1])return 3;
        if(solver.area[0]<1||solver.area[D-1]>(n-1)*(n-1))return 3;
        if constexpr(D==2){
            if(!(cin>>solver.admit)||(solver.admit&1)||!(solver.admit)||solver.admit>=(1u<<(n/2)))return 4;
        }else{
            B ok=0;
            for(int i=1;i<=solver.m-2;++i){
                B z;
                if(!(cin>>z)||(z&1)||z>=(1u<<(solver.m-i)))return 4;
                ok|=solver.hist[i]=z;
            }
            if(!ok)return 4;
            solver.prepare();
        }
        solver.run();
    }
    return cin.eof()?0:5;
}
int main(int argc,char**argv){
    if(argc!=2 && argc!=3)return 1;
    int n=atoi(argv[1]);if(n<4||n>K||n%2)return 2;
    if(argc==2)return solve<2>(n);
    if(atoi(argv[2])!=3||n<6)return 2;
    return solve<3>(n);
}
