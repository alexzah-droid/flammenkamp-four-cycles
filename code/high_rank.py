"""Feed the independent triples of cycle rank at least three, with no axis filter."""
from pathlib import Path
import sys
n=22
m=n//2
for line in Path(sys.argv[1]).read_text().splitlines():
    side,a,b,c,p,q,i,j,r=map(int,line.split())
    assert side==n
    if not j and r>=3:
        print(a,b,c,*((1<<(m-k))-2 for k in range(1,m-1)))
