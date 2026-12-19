"""List cyclic triples on side 22 with feasible tables but no ambiguity."""
from pathlib import Path
import sys
p=Path(sys.argv[1])
candidates=set()
for line in (p/'ambiguity-22.txt').read_text().splitlines():
    if line.startswith('witness'):continue
    n,a,b,c,k,v,e,d=map(int,line.split())
    if not (e or d):candidates.add((a,b,c))
for line in (p/'projection-22.txt').open():
    a,b,c=map(int,line.split()[:3])
    if (a,b,c) in candidates:
        print(a,b,c,end='')
        if len(sys.argv)>2:
            for i in range(1,10):print('',(1<<(11-i))-2,end='')
        print()
