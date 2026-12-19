"""Necessary arithmetic tests on two-area parameters, before any placements."""
from collections import defaultdict
from itertools import combinations

def signatures(m):
    # For each area and each multiplicity, keep the minimum sum of all
    # semiperimeters for each pair of row and column gap-sum parities.
    factors=defaultdict(set)
    for h in range(1,2*m):
        for w in range(1,2*m):
            factors[h*w].add((h,w))
    result={}
    for area,pairs in factors.items():
        tab=[{(0,0):0}]
        for _ in range(m-1):
            nxt={}
            for (p,q),v in tab[-1].items():
                for h,w in pairs:
                    key=((p+h)%2,(q+w)%2)
                    nxt[key]=min(nxt.get(key,4*m*m+1),v+h+w)
            tab.append(nxt)
        result[area]=tab
    return result

def tested(m,tab):
    for A,B in combinations(sorted(tab),2):
        for k in range(1,m):
            X,Y=tab[A][k],tab[B][m-k]
            if min(X.values())+min(Y.values())>2*m*m:
                yield A,B,k,0
                continue
            ok=any(v+Y.get(((m-p)%2,(m-q)%2),4*m*m+1)<=2*m*m
                   for (p,q),v in X.items())
            yield A,B,k,1+int(ok)

def counts(m):
    tab=signatures(m)
    stats=[0,0,0]
    for A,B,k,level in tested(m,tab):
        stats[level]+=1
    return 2*m,len(tab),sum(stats),sum(stats[1:]),stats[2]

if __name__=='__main__':
    for m in range(2,13): print(*counts(m))
