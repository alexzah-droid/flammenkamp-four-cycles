// At n=22 all boxes of a given area above 399 lie in one D4 orbit.
// Force one such box at the origin. Do not restrict subsequent boxes of
// the same area beyond the usual line tests and positive counts.
#ifndef FORCE_SCALAR
#define FORCE_SCALAR
#endif
#define main engine_main
#include "engine.cpp"
#undef main

int main(){
    const int n=22;
    Search<3> s(n);
    for(int i=1;i<=9;++i)s.hist[i]=(1u<<(11-i))-2;
    s.prepare();
    int a,b,c;
    while(cin>>a>>b>>c){
        if(a<=0||a>=b||b>=c||(c!=420&&c!=400&&c!=441))return 1;
        s.area[0]=a;s.area[1]=b;s.area[2]=c;
        fill(s.degree,s.degree+n,0);
        fill(s.partners,s.partners+n,0);
        s.nodes=s.hits=0;
        for(int e=0;e<3;e++)for(int h=1;h<n;h++){
            if(s.area[e]%h)continue;
            int w=s.area[e]/h;
            if(w>=n)continue;
            B mask=(1u<<(n-w))-1;
            for(int i=0;i+h<n;++i){
                s.addPair(i,i+h,w,e,mask);
                s.addPair(i+h,i,w,e,mask);
            }
        }
        Grid grid;grid.fill(s.all);
        int h=c==441?21:20;
        s.place(grid,s.all,s.all,0,0,0,h,0,c/h,2);
        cout<<n<<" "<<a<<" "<<b<<" "<<c<<" "<<s.nodes<<" "<<s.hits<<endl;
    }
    return cin.eof()?0:2;
}
