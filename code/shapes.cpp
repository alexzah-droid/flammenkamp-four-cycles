// Axis-parallel rectangles sharing an invariant. Each job specifies the top box.
// Output reports a completed job only after it has exhausted every continuation.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using B=uint32_t;
using Clock=chrono::steady_clock;
int first(B x){return __builtin_ctz(x);}
int pc(B x){return __builtin_popcount(x);}

template<int K> struct Search{
    using Grid=array<B,K>;
    const int n,nn;
    const B all;
    vector<Grid> lines;
    array<array<int,4>,K/2> rects;
    int points[2*K];
    int minSpan;
    // Bit w of widths[h] indicates that h x w is admissible.
    B widths[K];
    int mode;
    void configure(int height,int width){
        for(int h=1;h<n;h++){
            widths[h]=0;
            for(int w=1;w<n;w++){
                bool ok=false;
                switch(mode){
                case 0: ok=(w*height==h*width || w*width==h*height); break;
                case 1: ok=(w+h==width+height); break;
                case 2: ok=(w*h==width*height); break;
                case 3: ok=(abs(w-h)==abs(width-height)); break;
                }
                if(ok)widths[h]|=1u<<w;
            }
        }
    }
    B starts(B common,int i,int j,int w) const {
        B z=common&(common>>w);
        if(min(j-i,w)<minSpan){
            if(i==0||j==n-1)return 0;
            z&=~(1u|(1u<<(n-1-w)));
        }
        return z;
    }
    uint64_t nodes,hits;
    Search(int n):n(n),nn(n*n),all((1u<<n)-1),lines(nn*nn){
        for(int p=0;p<nn;p++)for(int q=0;q<p;q++){
            int a=p/n,b=p%n,x=q/n,y=q%n;
            int dx=x-a,dy=y-b;
            if(!dx||!dy)continue;
            int g=gcd(dx,dy);dx/=g;dy/=g;
            auto& L=lines[p*nn+q];
            for(int s:{1,-1}){
                for(int i=a+s*dx,j=b+s*dy; i>=0&&i<n&&j>=0&&j<n;i+=s*dx,j+=s*dy)
                    if(i!=x)L[i]|=1u<<j;
            }
            lines[q*nn+p]=L;
        }
    }
    void place(Grid grid,B rows,B cols,int k,int a,int b,int c,int d){
        int l=min(a,b),h=max(a,b);
        if(min(h-l,d-c)<minSpan && (l==0||h==n-1||c==0||d==n-1))return;
        int p=l*n+c,q=l*n+d,r=h*n+c,s=h*n+d;
        const auto& diag1=lines[p*nn+s];
        const auto& diag2=lines[q*nn+r];
        for(int i=0;i<k;i++){
            int z=points[i];
            if((diag1[z/n]|diag2[z/n])>>(z%n)&1u)return;
        }
        // Every previous collinear pair already forbids its entire line in grid.
        rows^=(1u<<l)|(1u<<h);
        cols^=(1u<<c)|(1u<<d);
        for(int i=0;i<K;i++)grid[i]&=cols&~(diag1[i]|diag2[i]);
        for(int z:{p,q,r,s}){
            const auto* masks=lines.data()+z*nn;
            for(int j=0;j<k;j++){
                const auto& bad=masks[points[j]];
                for(int i=0;i<K;i++)grid[i]&=~bad[i];
            }
        }
        rects[k/4]={l,h,c,d};
        points[k]=p;points[k+1]=q;points[k+2]=r;points[k+3]=s;
        visit(grid,rows,cols,k+4);
    }
    void visit(const Grid& g,B rows,B cols,int k){
        ++nodes;
        if(!rows){
            hits++;
            cout<<"solution";
            for(int i=0;i<k/4;i++){
                auto [a,b,c,d]=rects[i];
                cout<<" "<<a<<","<<b<<","<<c<<","<<d;
            }
            cout<<endl;return;
        }
        // common & (common >> span) enumerates legal left columns.
        int a=-1,best=10000;
        B support=0,partners=0;
        int options[K]={};
        for(B u=rows;u;u&=u-1){
            int i=first(u);
            if(pc(g[i])<2)return;
            for(B v=u&(u-1);v;v&=v-1){
                int j=first(v);
                B common=g[i]&g[j];
                if(!(common&(common-1)))continue;
                for(B ws=widths[j-i];ws;ws&=ws-1){
                    int w=first(ws);
                    B start=starts(common,i,j,w);
                    int t=pc(start);
                    options[i]+=t;options[j]+=t;
                    support|=start|(start<<w);
                }
            }
            if(options[i]==0)return;
            if(options[i]<best){a=i;best=options[i];}
        }
        if(support!=cols)return;
        partners=rows^(1u<<a);
        for(;partners;partners&=partners-1){
            int b=first(partners);
            B common=g[a]&g[b];
            for(B ws=widths[abs(a-b)];ws;ws&=ws-1){
                int w=first(ws);
                for(B z=starts(common,min(a,b),max(a,b),w);z;z&=z-1){
                    int c=first(z);
                    place(g,rows,cols,k,a,b,c,c+w);
                }
            }
        }
    }
    int run(){
        int height,width,c;
        while(cin>>mode>>height>>width>>c){
            if(mode<0||mode>3||height<1||height>=n||width<1||c<0||c+width>=n)return 2;
            auto start=Clock::now();
            minSpan=min(height,width);
            configure(height,width);
            nodes=hits=0;
            Grid grid;grid.fill(all);
            place(grid,all,all,0,0,height,c,c+width);
            cout<<"done "<<height<<" "<<width<<" "<<c<<" "<<nodes<<" "<<hits<<" "
                <<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
        return 0;
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int n=atoi(argv[1]);
    if(n<2||n%2||n>30)return 2;
    if(n<=16)return Search<16>(n).run();
    if(n>24)return Search<32>(n).run();
    return Search<24>(n).run();
}
