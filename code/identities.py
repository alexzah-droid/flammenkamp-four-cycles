"""Small brute-force checks, independent of the two C++ search programs."""
from itertools import permutations
from collections import Counter
from math import isqrt, comb
from profiles import profiles, row

def all_pairs(labels):
    if not labels:
        yield ()
        return
    i=labels[0]
    for k,j in enumerate(labels[1:],1):
        for ps in all_pairs(labels[1:k]+labels[k+1:]):
            yield ((i,j),)+ps

def dimers(m,r):
    # Coefficients of the product of path matching polynomials.
    c=Counter({0:1})
    for s in range(r):
        L=len(range(s,m,r))
        d=Counter()
        for i,v in c.items():
            for j in range(L//2+1):
                d[i+j]+=v*comb(L-j,j)
        c=d
    return c

def check_identities():
    for m in range(1,16):
        D=isqrt(m-1)
        data=profiles(m,D)
        if m<=8:
            direct=Counter()
            for p in permutations(range(m)):
                delta=[j-i for i,j in enumerate(p)]
                if max(map(abs,delta))<=D:
                    direct[tuple(delta.count(i) for i in range(-D,D+1))]+=1
            assert dict(direct)==data
        for r in range(1,D+1):
            c=dimers(m,r)
            assert sum(v for v in c.values())==sum(num for pat,num in data.items()
                   if all(k==0 or abs(i-D) in (0,r) for i,k in enumerate(pat)))
            for k,v in c.items():
                target=[0]*(2*D+1)
                target[D]=m-2*k
                target[D-r]=target[D+r]=k
                assert data[tuple(target)]==v
        if m>6:continue
        axis=[]
        for ps in all_pairs(tuple(range(2*m))):
            lengths=[y-x for x,y in ps]
            t=sum(y<m for x,y in ps)
            deficit=m*m-sum(lengths)
            a=m-min(lengths)
            assert 0<=t<=a and 2*t*t<=deficit<=2*t*(2*a-t)
            axis.append(lengths)
        if m<=4:
            count=same=0
            for x in axis:
                for y in axis:
                    for z in permutations(y):
                        A=[h*w for h,w in zip(x,z)]
                        if min(A)>m*(m-1):
                            count+=1
                            same+=int(len(set(A))==1)
            assert (count,same)==row(m)[-2:]
    print('Pairings, displacement profiles and two-area identities passed.')

if __name__=='__main__': check_identities()
