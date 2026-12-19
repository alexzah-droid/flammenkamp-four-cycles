"""Look for dependent-ratio ambiguities invisible to total area counts,
but visible after forgetting orientations. Output is input for ambiguity.cpp.
"""
from pathlib import Path
import sys
from area_graphs import factors,changes
from pooled import shapes
if not __debug__:raise RuntimeError('Assertions must be enabled')
def tasks(root):
    f=factors(22)
    for line in (root/'graphs-22.txt').read_text().splitlines():
        board,a,b,c,p,q,i,j,r=map(int,line.split())
        if not j or r<3:continue
        t=a,b,c
        items=[(k,X,Y) for flag,k,X,Y in changes(t,(p,q,i,j),f,22) if not flag and shapes(X)!=shapes(Y)]
        yield t,items
if __name__=='__main__':
    for t,items in tasks(Path(sys.argv[1])):
        print(*t,len(items))
        for k,X,Y in items:print(0,k,*(x for e in X+Y for x in e))

def verify(root):
    from collections import Counter
    from verify_three import pairing
    expected={tuple(map(int,s.split()[1:4])) for s in (root/'graphs-22.txt').read_text().splitlines()
              if int(s.split()[-2]) and int(s.split()[-1])>=3}
    projected=set()
    for line in (root/'projection-22.txt').open():
        t=tuple(map(int,line.split()[:3]))
        if t in expected:projected.add(t)
    assert len(expected)==27 and len(projected)==26 and expected-projected=={(6,18,54)}
    pending=None
    for line in (root/'same-totals-22.txt').read_text().splitlines():
        v=line.split()
        if v[0]=='witness':
            assert v[1]=='0' and len(v)==24 and pending is None
            cells=[tuple(map(int,z.split(','))) for z in v[2:]]
            assert all(len(e)==2 and all(1<=x<=21 for x in e) for e in cells)
            X,Y=cells[:11],cells[11:]
            assert shapes(X)!=shapes(Y)
            P,Q=(Counter(h*w for h,w in tab) for tab in (X,Y))
            assert P==Q
            pending=tuple(sorted(P))
            for u,w in zip(zip(*X),zip(*Y)):
                assert sorted(u)==sorted(w)
                pairing(tuple(sorted(u,reverse=True)))
        else:
            n,a,b,c,k,nodes,x,y=map(int,v)
            t=a,b,c
            expected.remove(t)
            assert n==22 and k>=0 and nodes>=0 and y==0 and x==int(t in projected)
            assert pending==(t if x else None)
            pending=None
    assert not expected and pending is None
    print('Dependent triples admitting a change of shapes at fixed totals:',len(projected))
