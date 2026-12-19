"""Reconstruct the projected side-22 triples outside the stated exclusions.
List just the cyclic ones by default. 'jobs' prints matching engine input.
"""
from collections import Counter
from math import lcm
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Assertions must be enabled')

def pending(root):
    graphs={}
    for line in (root/'graphs-22.txt').read_text().splitlines():
        n,a,b,c,p,q,i,j,r=map(int,line.split())
        assert n==22 and (a,b,c) not in graphs
        graphs[a,b,c]=(j,r)
    extra={tuple(map(int,t.split()[:3])) for t in (root/'rigid-22.txt').read_text().splitlines()}
    from shared import shared
    overlap=set(shared(root/'graphs-22.txt'))
    assert len(overlap)==55
    excluded=0
    ranks=Counter()
    todo=[]
    for line in (root/'projection-22.txt').open():
        T=tuple(map(int,line.split()[:3]))
        a,b,c=T
        j,r=graphs.get(T,(0,0))
        if j or c==441 or T in extra or r>=3:continue
        if T in overlap:
            excluded+=1
            continue
        ranks[r]+=1
        if not r:continue
        L=lcm(*T)
        UV=[(u,a*b*c//u) for u in range(L,21*a+1,L)
            if a*b*c%u==0 and a*b*c//u%L==0 and a*b*c//u<=21*a]
        assert len(UV)==r
        todo.append((*T,r,*(z for pair in UV for z in pair)))
    assert excluded==52 and len(todo)==1072 and sum(ranks.values())==484770
    assert ranks==Counter({0:483698,1:942,2:130})
    return ranks,todo

def write(root,jobs=False):
    ranks,todo=pending(root)
    print('Remaining by cycle rank',sorted(ranks.items()),file=sys.stderr)
    for row in todo:
        if jobs:
            print(*row[:3],*((1<<(11-k))-2 for k in range(1,10)))
        else:print(*row)

if __name__=='__main__':write(Path(sys.argv[1]),len(sys.argv)>2 and sys.argv[2]=='jobs')
