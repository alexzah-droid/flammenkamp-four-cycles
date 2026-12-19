"""When does the multiset of all side lengths determine the shapes up to rotation?
Use the projection, signed ranks and *positive* v3 witnesses, then explicitly
enumerate ordered tables only in the residual cases. No line test.
"""
from collections import Counter, defaultdict
from pathlib import Path
import sys
from area_graphs import factors
from verify_three import pairing
if not __debug__:raise RuntimeError('Assertions must be enabled')

def dimension(t,f):
    # Unsigned incidence, with a loop contributing twice at its vertex.
    # A left null vector alternates signs, hence one degree of freedom
    # per bipartite component. Skip isolated vertices altogether.
    adj=defaultdict(set)
    edges=0
    for area in t:
        for i,j in f[area]:
            if i<=j:
                adj[i].add(j)
                adj[j].add(i)
                edges+=1
    d=edges-len(adj)
    signs={}
    for i in adj:
        if i in signs:continue
        queue=[i]
        signs[i]=1
        bip=True
        while queue:
            u=queue.pop()
            for v in adj[u]:
                if v not in signs:
                    queue.append(v)
                    signs[v]=-signs[u]
                elif signs[v]==signs[u]:bip=False
        d+=int(bip)
    return d

def shapes(X):
    return tuple(sorted((min(a,b),max(a,b)) for a,b in X))

def residual(t,f):
    # Enumerate unordered multisets of directed cells, using all three areas.
    # Combined lower bounds on unfinished sums only accelerate this step.
    cells=[p for k in t for p in f[k]]
    bits=[1<<t.index(h*w) for h,w in cells]
    low=[min(h+w for h,w in cells[i:]) for i in range(len(cells))]
    partial=[]
    def visit(i,k,h,w,mask):
        if h+k>121 or w+k>121 or h+w+k*low[i]>242 or bin(7^mask).count('1')>k:return
        if not k:
            if h%2==0 or w%2==0:return
            profiles=tuple(tuple(sorted(q,reverse=True)) for q in zip(*partial))
            for g in profiles:
                if any(sum(g[:j])>j*(22-j) for j in range(1,12)):return
                if pairing(g,required=False) is None:return
            yield tuple(partial),profiles
            return
        for j in range(i,len(cells)):
            a,b=cells[j]
            partial.append((a,b))
            yield from visit(j,k-1,h+a,w+b,mask|bits[j])
            partial.pop()
    by_separate={}
    by_pool={}
    n=0
    for record,profiles in visit(0,11,0,0,0):
        n+=1
        pool=tuple(sorted(profiles[0]+profiles[1]))
        s=shapes(record)
        for key,d in [(pool,by_pool),(profiles,by_separate)]:
            if key not in d:d[key]={}
            d[key].setdefault(s,record)
    assert n
    def witness(groups):
        return next((list(d.values())[:2] for d in groups.values() if len(d)>1),[])
    return n,len(by_separate),len(by_pool),witness(by_separate),witness(by_pool)

def classify(root):
    f=factors(22)
    dim={}
    dep=set()
    for line in (root/'graphs-22.txt').read_text().splitlines():
        board,a,b,c,p,q,i,j,r=map(int,line.split())
        t=a,b,c
        if j:dep.add(t)
        d=dimension(t,f)
        assert d==(r+int(j>0))//2
        if d:dim[t]=d
    projected=set()
    for line in (root/'projection-22.txt').open():
        t=tuple(map(int,line.split()[:3]))
        if t in dim:projected.add(t)
    yes=set()
    for line in (root/'ambiguity-22.txt').read_text().splitlines():
        if not line.startswith('witness '):continue
        v=[tuple(map(int,z.split(','))) for z in line.split()[2:]]
        X,Y=v[:11],v[11:]
        if shapes(X)==shapes(Y):continue
        t=tuple(sorted({h*w for h,w in X}))
        assert t in projected and set(t)=={h*w for h,w in Y}
        assert len(X)==len(Y)==11
        for u,w in zip(zip(*X),zip(*Y)):
            assert sorted(u)==sorted(w)
            pairing(tuple(sorted(u,reverse=True)))
        yes.add(t)
    print('Positive dimension, projected, already witnessed:',len(dim),len(projected),len(yes),file=sys.stderr)
    assert (len(dim),len(projected),len(yes))==(626,479,461)
    assert (len(yes-dep),len(yes&dep))==(193,268)
    assert (projected-yes)-dep=={(108,120,180)}
    counts=Counter()
    totals=Counter()
    for t in sorted(projected-yes):
        n,m,b,x,y=residual(t,f)
        assert not x and not y
        totals.update(tables=n,profiles=m,pooled=b)
        counts[bool(x),bool(y)]+=1
        yield ' '.join(map(str,(*t,n,m,b,int(bool(x)),int(bool(y)))))
    assert totals==dict(tables=17571,profiles=17568,pooled=1456)
    print('Residual (separate, pooled):',dict(counts),file=sys.stderr)
    print('Existing positive witnesses, independent / dependent:',len(yes-dep),len(yes&dep),file=sys.stderr)

def verify(root):
    assert list(classify(root))==(root/'pooled-22.txt').read_text().splitlines()

if __name__=='__main__':
    for line in classify(Path(sys.argv[1])):print(line,flush=True)
