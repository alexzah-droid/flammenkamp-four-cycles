"""Enumerate induced cycles independently of the formula for table moves.
Every cycle is generated from its smallest vertex in both directions.
No enumeration of whole fibers is needed for the nonnegative connectivity test.
"""
from collections import Counter, defaultdict
from pathlib import Path
from area_graphs import basis, factors
import sys
if not __debug__: raise RuntimeError('Assertions must be enabled')

def induced(T,f):
    graph=defaultdict(set)
    for t in T:
        for h,w in f[t]:
            graph[h].add(-w)
            graph[-w].add(h)
    def edge(h,w):return (max(h,w),-min(h,w))
    def visit(path):
        start,last=path[0],path[-1]
        for new in graph[last]:
            if new<=start or new in path:continue
            if any(v in graph[new] for v in path[1:-1]):continue
            if len(path)>=3 and start in graph[new]:
                if path[1]<new:
                    circle=path+[new,start]
                    yield frozenset(edge(x,y) for x,y in zip(circle,circle[1:]))
            else:yield from visit(path+[new])
    cycles=list(c for a in graph for c in visit([a]))
    assert len(set(cycles))==len(cycles)
    return set(cycles)

def predicted(T,par,n):
    a,b,c=T
    if par:
        p,q,i,j=par
        if j==2:return False
        return any(u*p**j<n and v*p**j<n and u*v*(p*q)**j==b
                   for u in range(1,n//p**j+1) for v in range(1,n//p**j+1))
    # Neighbouring hexagons are indexed by U, U*B/A, U*C/A.
    from math import lcm
    L=lcm(*T)
    return any(a*b*c%u==0 and a*b*c//u<=a*(n-1)
               and a*b*c//u%L==0
               and all(u*t%(a*L)==0 and a*b*c//u*a%(L*t)==0 for t in (b,c))
               for u in range(L,a*a*(n-1)//c+1,L))

def check(src):
    f=factors(22)
    result=Counter();lengths=Counter();bad=[]
    for line in Path(src).read_text().splitlines():
        n,a,b,c,p,q,i,j,r=map(int,line.split())
        if not r:continue
        T=a,b,c
        par=(p,q,i,j) if j else None
        base={frozenset(P+Q) for P,Q in basis(T,par,f,n)}
        cycles=induced(T,f)
        # Equality of the two sets is equivalent to connectivity here.
        # The distinguished moves form an integral basis of the cycle lattice.
        assert len(base)==r
        more=cycles-base
        assert bool(more)==predicted(T,par,n)
        result[j, bool(more)]+=1
        lengths.update((j,len(s)//2) for s in more)
        if more:bad.append(T)
    return result,lengths,bad

if __name__=='__main__':
    data=check(sys.argv[1])
    print(*data,sep='\n')
