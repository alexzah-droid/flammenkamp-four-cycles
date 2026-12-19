// Apply the exact cover engine to all possible integer displacements
// for the strict minimum-area threshold. No common-area assumption.
#define main group_main
#include "cover.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int m=atoi(argv[1]);if(m<1||m>15)return 2;
    n=2*m;N=n*n;make_table();
    vector<Box> boxes;
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)for(int t=1-m;t<m;t++){
        int a=i+m+t,b=j+m-t;
        if(t*t>=m||a<m||a>=n||b<m||b>=n)continue;
        U ends=(1ULL<<i)|(1ULL<<a)|(1ULL<<(j+n))|(1ULL<<(b+n));
        boxes.push_back({i,a,j,b,{i*n+j,i*n+b,a*n+j,a*n+b},ends});
    }
    Cover search(boxes);
    search.prepare();search.dfs(0,(1ULL<<(2*n))-1);
    cout<<n<<" "<<boxes.size()<<" "<<search.states<<" "<<search.answers<<endl;
}
