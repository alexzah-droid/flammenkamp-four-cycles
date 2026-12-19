// Forced matchings at semiperimeter 2m. Usage: ./tight m r
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Word=uint64_t;
struct Box { int i,j; array<int,4> p; };
int m,n,r;
vector<Box> boxes;
vector<int> cell;
int partner(int i){return i+m+(r?((i/r)%2?-r:r):0);}
void candidates(){
    n=2*m;
    cell.assign(n*n,-1);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
        int a=partner(i),b=partner(j);
        if(a-i+b-j!=n)continue;
        Box box{i,j,{i*n+j,i*n+b,a*n+j,a*n+b}};
        for(int p:box.p)cell[p]=int(boxes.size());
        boxes.push_back(box);
    }
}
template<int W> struct Bits {
    Word v[W]{};
    void set(int i){v[i/64]|=Word(1)<<(i%64);}
    void drop(const Bits& b){for(int w=0;w<W;w++)v[w]&=~b.v[w];}
    int degree(const Bits& b)const{
        int d=0;
        for(int w=0;w<W;w++)d+=__builtin_popcountll(v[w]&b.v[w]);
        return d;
    }
};
template<int W>struct Engine{
    using Mask=Bits<W>;
    int k=int(boxes.size()),num=r?2*m:4*m;
    vector<Mask> conflict,third,byLabel;
    vector<array<int,4>> labels;
    bool used[128]{};
    int path[48]{};
    Word nodes=0,solutions=0;
    void prepare(){
        conflict.resize(k);third.resize(k*k);byLabel.resize(num);labels.resize(k);
        for(int u=0;u<k;u++){
            int i=boxes[u].i,j=boxes[u].j;
            labels[u]={i,m+j,2*m+(i+j)%m,3*m+(i-j+m)%m};
            for(int l:labels[u])if(l<num)byLabel[l].set(u);
            for(int v=0;v<=u;v++){
                if(i==boxes[v].i||j==boxes[v].j){
                    conflict[u].set(v);conflict[v].set(u);
                    if(u!=v)continue;
                }
                Mask blocked{};
                for(int p:boxes[u].p)for(int q:boxes[v].p){
                    int a=p/n,b=p%n,dx=q/n-a,dy=q%n-b;
                    if(!dx||!dy)continue;
                    int g=gcd(dx,dy); dx/=g;dy/=g;
                    for(int s:{1,-1})
                        for(int x=a+s*dx,y=b+s*dy;x>=0&&x<n&&y>=0&&y<n;x+=s*dx,y+=s*dy){
                            int t=cell[x*n+y]; if(t<0||t==u||t==v)continue;
                            if(u==v){conflict[u].set(t);conflict[t].set(u);}
                            else blocked.set(t);
                        }
                }
                if(u!=v)third[u*k+v]=third[v*k+u]=blocked;
            }
        }
        // Diagonal injectivity for r=0 follows already from the diagonal lines
        // above. Check explicitly that every shared label gives a conflict.
        for(int u=0;u<k;u++)for(int l:labels[u])if(l<num){
            Mask check=byLabel[l];check.drop(conflict[u]);
            for(auto a:check.v)if(a)abort();
        }
    }
    void dfs(Mask live,int d){
        nodes++;
        if(d==m){
            solutions++;
            cout<<"solution";
            for(int t=0;t<m;t++){
                auto b=boxes[path[t]];
                cout<<" "<<b.p[0]/n<<","<<b.p[3]/n<<","<<b.p[0]%n<<","<<b.p[3]%n;
            }
            cout<<endl;return;
        }
        int best=k+1,pivot=-1;
        for(int l=0;l<num;l++)if(!used[l]){
            int c=live.degree(byLabel[l]);if(!c)return;
            if(c<best){best=c;pivot=l;}
        }
        for(int w=0;w<W;w++)for(Word t=live.v[w]&byLabel[pivot].v[w];t;t&=t-1){
            int u=64*w+__builtin_ctzll(t);
            Mask next=live;next.drop(conflict[u]);
            for(int j=0;j<d;j++)next.drop(third[u*k+path[j]]);
            path[d]=u;
            for(int l:labels[u])if(l<num)used[l]=true;
            dfs(next,d+1);
            for(int l:labels[u])if(l<num)used[l]=false;
        }
    }
    void run(){
        prepare();Mask all;
        for(int i=0;i<k;i++)all.set(i);
        dfs(all,0);
        cout<<m<<" "<<r<<" "<<k<<" "<<nodes<<" "<<solutions<<endl;
    }
};
int solve(){
    if(boxes.size()<=128)Engine<2>().run();
    else if(boxes.size()<=256)Engine<4>().run();
    else if(boxes.size()<=384)Engine<6>().run();
    else if(boxes.size()<=576)Engine<9>().run();
    else Engine<16>().run();
    return 0;
}

#ifndef AXIS_FILE
int main(int argc,char**argv){
    if(argc!=3)return 1;
    m=atoi(argv[1]);r=atoi(argv[2]);
    if(m<1||m>31||r<0||(r && m%(2*r)))return 2;
    candidates();
    return solve();
}
#endif
