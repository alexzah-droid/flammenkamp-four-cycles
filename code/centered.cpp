// Fixed central unit square and m-1 rectangles at semiperimeter 2m+2.
// The partner permutations on both reduced halves have displacement +/-r.
#define AXIS_FILE
#include "tight.cpp"
int main(int argc,char** argv){
    if(argc!=3)return 1;
    m=atoi(argv[1]);r=atoi(argv[2]);
    if(m<3||m>41||r<1||(m-1)%(2*r))return 2;
    n=2*m;
    cell.assign(n*n,-1);
    auto add=[](int i,int j,int a,int b){
        Box box{i,j,{i*n+j,i*n+b,a*n+j,a*n+b}};
        for(int p:box.p){
            if(cell[p]!=-1)abort();
            cell[p]=int(boxes.size());
        }
        boxes.push_back(box);
    };
    add(m-1,m-1,m,m);
    for(int i=0;i<m-1;i++)for(int j=0;j<m-1;j++){
        int a=1+partner(i),b=1+partner(j);
        if(a-i+b-j==n+2)add(i,j,a,b);
    }
    if(int(boxes.size())!=1+(m-1)*(m-1)/2)abort();
    return solve();
}
