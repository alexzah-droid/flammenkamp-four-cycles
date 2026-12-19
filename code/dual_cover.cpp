// Independent full search. Combine two area groups. Allow single-area leaves
// and filter them afterwards. Every two-area configuration belongs to one run.
#define main cover_main
#include "cover.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=2 && argc!=4)return 1;
    n=atoi(argv[1]); if(n%2||n<4||n>24)return 2;
    N=n*n;make_table();
    map<int,vector<Box>> groups;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=0;c<n;c++)for(int d=c+1;d<n;d++){
        U ends=(1ULL<<a)|(1ULL<<b)|(1ULL<<(c+n))|(1ULL<<(d+n));
        groups[(b-a)*(d-c)].push_back({a,b,c,d,{a*n+c,a*n+d,b*n+c,b*n+d},ends});
    }
    for(auto& x:groups)for(auto& y:groups)if(x.first<y.first){
        if(argc==4 && (x.first!=atoi(argv[2])||y.first!=atoi(argv[3])))continue;
        auto B=x.second;
        B.insert(B.end(),y.second.begin(),y.second.end());
        Cover solver(B);solver.prepare();solver.dfs(0,(1ULL<<(2*n))-1);
        cout<<n<<" "<<x.first<<" "<<y.first<<" "<<B.size()<<" "<<solver.states<<" "<<solver.answers<<endl;
    }
    return 0;
}
