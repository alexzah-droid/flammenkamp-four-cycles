"""Recover a shape table by leaf elimination, with one pass per forest.
The caller supplies multiplicities of lengths on both axes. Passing the
pooled counts on both axes instead gives twice the count on the diagonal
and the unordered counts off it, mirrored. No line test or axis pairing.
"""
from collections import Counter
from pathlib import Path
import sys
from area_graphs import factors
if not __debug__:raise RuntimeError('Assertions must be enabled')

def order(edges):
    # Positive labels for rows, negative labels for columns.
    neighbors={}
    for h,w in edges:
        neighbors.setdefault(h,set()).add(-w)
        neighbors.setdefault(-w,set()).add(h)
    todo=[i for i in neighbors if len(neighbors[i])==1]
    result=[]
    while todo:
        i=todo.pop()
        if not neighbors[i]:continue
        j=neighbors[i].pop()
        neighbors[j].remove(i)
        if len(neighbors[j])==1:todo.append(j)
        result.append((i,j))
    if len(result)!=len(edges):raise ValueError('cyclic support')
    return result

def recover(steps,rows,cols):
    left=dict(rows)
    left.update({-i:n for i,n in cols.items()})
    ans={}
    for i,j in steps:
        x=left.pop(i,0)
        if not x:continue
        if x<0 or x>left.get(j,0):return None
        left[j]-=x
        ans[(i,-j) if i>0 else (j,-i)]=x
    if any(left.values()):return None
    return ans

def verify(root):
    f=factors(22)
    # graphs-22 lists exactly the cyclic or dependent triples.
    excluded={tuple(map(int,s.split()[1:4])) for s in (root/'graphs-22.txt').read_text().splitlines()}
    count=0
    for line in (root/'projection-22.txt').open():
        a,b,c,*data=map(int,line.split())
        t=a,b,c
        if t in excluded or c==441:continue
        steps=order(f[a]+f[b]+f[c])
        X=Counter()
        R=Counter()
        S=Counter()
        for code in data:
            h=code//3+1
            w=t[code%3]//h
            X[h,w]+=1
            R[h]+=1
            S[w]+=1
        assert recover(steps,R,S)==dict(X)
        P=R+S
        Y=recover(steps,P,P)
        assert Y is not None
        assert all(Y.get((h,w),0)==X[h,w]+X[w,h] for h,w in f[a]+f[b]+f[c])
        count+=1
    assert count==483698
    print('Forest reconstructions, separate and pooled:',count)

if __name__=='__main__':verify(Path(sys.argv[1]))
