"""Support graphs for three areas. Emit every dependent or cyclic triple.
Build a basis by the arithmetic rule and check it against the graph rank.
The second mode supplies all bounded table differences to ambiguity.cpp.
"""
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import sys
if not __debug__: raise RuntimeError('Assertions must be enabled')

def factors(n):
    f=defaultdict(list)
    for h in range(1,n):
        for w in range(1,n):f[h*w].append((h,w))
    return dict(f)

def dependent(n,f):
    D=(n-1)**2
    dep={}
    for p in range(2,n):
        for q in range(1,p):
            if gcd(p,q)>1:continue
            j=2
            while p**j<=D:
                for i in range(1,j):
                    if gcd(i,j)>1:continue
                    for t in range(1,D//p**j+1):
                        key=(t*q**j,t*q**(j-i)*p**i,t*p**j)
                        if all(x in f for x in key):
                            assert key not in dep
                            dep[key]=(p,q,i,j)
                j+=1
    return dep

def rank(a,b,c,f,n):
    parent={}
    count=0
    for u in (a,b,c):
        for h,w in f[u]:
            v=w+n
            while h in parent:h=parent[h]
            while v in parent:v=parent[v]
            if h==v:count+=1
            else:parent[h]=v
    return count

def basis(T,ratios,f,n):
    a,b,c=T
    if ratios:
        p,q,i,j=ratios
        S=set(h for h,w in f[b])
        for h in sorted(S):
            hs=[h]
            while len(hs)<j and hs[-1]%q==0 and hs[-1]//q*p in S:
                hs.append(hs[-1]//q*p)
            if len(hs)==j:
                yield ([(h,b//h) for h in hs],
                       [(h,b//hs[(t+i)%j]) for t,h in enumerate(hs)])
    else:
        # The three heights are U/A, U/B, U/C. Widths are V/A, V/B, V/C.
        # Edges are the off-diagonal entries. Lower-to-upper swap is a hexagon.
        L=lcm(a,b,c)
        z,r=divmod(a*b*c,L*L)
        if r:return
        for t in range(1,z+1):
            if z%t:continue
            U,V=t*L,(z//t)*L
            if max(U,V)>(n-1)*a:continue
            yield ([(U//k,V//T[(l+1)%3]) for l,k in enumerate(T)],
                   [(U//k,V//T[(l-1)%3]) for l,k in enumerate(T)])

def generate(n):
    f=factors(n);dep=dependent(n,f)
    for T in combinations(sorted(f),3):
        r=rank(*T,f,n)
        if T not in dep and not r:continue
        ratios=dep.get(T)
        moves=list(basis(T,ratios,f,n))
        assert len(moves)==r,(T,r,moves)
        for X,Y in moves:
            assert sorted(h for h,w in X)==sorted(h for h,w in Y)
            assert sorted(w for h,w in X)==sorted(w for h,w in Y)
            assert set(X).isdisjoint(Y) and all(0<h<n and 0<w<n and h*w in T for h,w in X+Y)
        yield (n,*T,*(ratios or (0,0,0,0)),r)

def changes(T,ratios,f,n):
    # Pick a spanning forest. Every chord is an integer coordinate for the
    # cycle lattice and the sum of absolute chord coefficients is at most 2m.
    edges=[e for u in T for e in f[u]]
    adj=defaultdict(list)
    cycles=[]
    for idx,(h,w) in enumerate(edges):
        def find(a,prev):
            if a==w+n:return []
            for v,k in adj[a]:
                if v==prev:continue
                l=find(v,a)
                if l is not None:return [k]+l
            return None
        path=find(h,-1)
        if path is None:
            adj[h].append((w+n,idx));adj[w+n].append((h,idx))
        else:
            assert len(path)%2==1
            cycles.append([(k,1 if t%2==0 else -1) for t,k in enumerate([idx]+path)])
    assert len(cycles)==len(list(basis(T,ratios,f,n)))
    changeset=[]
    v=[0]*len(edges)
    def visit(i,budget,started):
        if i==len(cycles):
            if not started or sum(map(abs,v))>n:return
            X=[e for e,c in zip(edges,v) for _ in range(c)]
            Y=[e for e,c in zip(edges,v) for _ in range(-c)]
            S=Counter(h*w for h,w in X)
            R=Counter(h*w for h,w in Y)
            miss=sum(not (S[z] and R[z]) for z in T)
            if len(X)+miss<=n//2:
                changeset.append((int(S!=R),len(X),X,Y))
            return
        for k in range(-budget if started else 0,budget+1):
            for ix,t in cycles[i]:v[ix]+=k*t
            visit(i+1,budget-abs(k),started or k!=0)
            for ix,t in cycles[i]:v[ix]-=k*t
    visit(0,n,False)
    return sorted(changeset)

def supply(n,file):
    f=factors(n)
    for line in Path(file).read_text().splitlines():
        board,a,b,c,p,q,i,j,r=map(int,line.split())
        assert board==n
        if not r:continue
        T=a,b,c
        items=changes(T,(p,q,i,j) if j else None,f,n)
        print(*T,len(items))
        for mode,size,X,Y in items:
            print(mode,size,*(x for e in X+Y for x in e))

if __name__=='__main__':
    n=int(sys.argv[1])
    if len(sys.argv)==2:
        for record in generate(n):print(*record)
    else:supply(n,sys.argv[2])
