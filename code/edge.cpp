// Congruent rectangles at the upper endpoint of the deficit bound.
// Input consists of m forced pairs, in the same order on both axes.
#define AXIS_FILE
#include "tight.cpp"
int main(int argc, char** argv){
    if(argc!=3)return 1;
    m=atoi(argv[1]);r=atoi(argv[2]); // r is the positive shortfall a here
    if(m<1||m>31||r<=0||4*r*r%m)return 2;
    n=2*m;
    int p=m-r,q=m+r-4*r*r/m;
    if(q<m||p<=0)return 2;
    cell.assign(n*n,-1);
    vector<int> x(m),y(m),seen(n);
    for(int i=0;i<m;i++){
        if(!(cin>>x[i]>>y[i])||x[i]<0||y[i]>=n||x[i]>=y[i])return 3;
        if(++seen[x[i]]!=1||++seen[y[i]]!=1)return 3;
        if(y[i]-x[i]!=p&&y[i]-x[i]!=q)return 3;
    }
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
        if(y[i]-x[i]==y[j]-x[j])continue;
        Box box{i,j,{x[i]*n+x[j],x[i]*n+y[j],y[i]*n+x[j],y[i]*n+y[j]}};
        for(int z:box.p)cell[z]=int(boxes.size());
        boxes.push_back(box);
    }
    if(int(boxes.size())*2!=m*m)return 4;
    return solve();
}
