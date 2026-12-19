// Second geometric program. Read one triple per line. All three groups of
// rectangles are admitted. The auditor subsequently filters proper subsets.
#define main cover_main
#include "cover.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=2)return 1;
    n=atoi(argv[1]);if(n%2||n<6||n>16)return 2;
    N=n*n;make_table();
    map<int,vector<Box>> lists;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=0;c<n;c++)for(int d=c+1;d<n;d++){
        U ends=(1ULL<<a)|(1ULL<<b)|(1ULL<<(c+n))|(1ULL<<(d+n));
        lists[(b-a)*(d-c)].push_back({a,b,c,d,{a*n+c,a*n+d,b*n+c,b*n+d},ends});
    }
    int x,y,z;
    while(cin>>x>>y>>z){
        if(!(x<y&&y<z))return 3;
        vector<Box> candidates;
        for(int p:{x,y,z}){
            const auto& g=lists.at(p);
            candidates.insert(candidates.end(),g.begin(),g.end());
        }
        Cover solver(candidates);solver.prepare();solver.dfs(0,(1ULL<<(2*n))-1);
        cout<<n<<" "<<x<<" "<<y<<" "<<z<<" "<<candidates.size()<<" "<<solver.states<<" "<<solver.answers<<endl;
    }
}
