"""All independent triples at n=22 whose two basic cycles have a common edge."""
from pathlib import Path
from math import lcm
import sys
if not __debug__:raise RuntimeError('Assertions must be enabled')

def shared(path):
    selected=[]
    for line in Path(path).read_text().splitlines():
        n,a,b,c,p,q,i,j,r=map(int,line.split())
        if j or r!=2:continue
        L=lcm(a,b,c)
        indices=[u for u in range(L,(n-1)*a+1,L) if (a*b*c)%(u*L)==0 and a*b*c//u<=(n-1)*a]
        assert len(indices)==2
        u,v=indices
        # The removal/addition neighbours have indices in the ratios x, y/x, y.
        if v*a==u*b or v*b==u*c or v*a==u*c:
            selected.append((a,b,c))
    return selected

if __name__=='__main__':
    from run_tri import run
    jobs={T:tuple((1<<(11-i))-2 for i in range(1,10)) for T in shared(sys.argv[1])}
    assert len(jobs)==55
    run(22,jobs,sys.argv[2],sys.argv[3],int(sys.argv[4]))
