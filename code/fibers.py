"""Sharpness of the fixed-margin bounds for two independent basic moves.

Input is the rank log, before any geometric exclusions. Enumerate only the
margins that can attain the upper bounds 6 and 8. Positive witnesses are
actual axis pairings, reconstructed without the geometric line tests.
"""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys
from area_graphs import basis,factors
from verify_three import pairing
if not __debug__:raise RuntimeError('Assertions must be enabled')

def test(T,f):
    P,Q=basis(T,None,f,22)
    shared=set(P[0]+P[1])&set(Q[0]+Q[1])
    assert len(shared)<=1
    if shared:
        k=next(iter(shared))
        X,Y=(next(M for M in pair if k not in M) for pair in (P,Q))
        # For x=y=2, remove the deficit of one at the shared entry.
        # Apply the first switch once to obtain a nonnegative table.
        base=Counter(X*2+Y*2)
        base.subtract([k])
        base.subtract(X)
        base.update(next(M for M in P if k in M))
        assert min(base.values())>=0 and sum(base.values())==11
        yield 8,list(base.elements())
    else:
        cells=[e for t in T for e in f[t]]
        for x,y in [(2,1),(1,2)]:
            for pair in combinations_with_replacement(cells,2):
                yield 6,P[0]*x+Q[0]*y+list(pair)

def count(path):
    f=factors(22)
    data=Counter();examples=[]
    for line in Path(path).read_text().splitlines():
        n,a,b,c,p,q,i,j,r=map(int,line.split())
        if j or r!=2:continue
        T=a,b,c
        for size,record in test(T,f):
            H,W=(tuple(sorted(col,reverse=True)) for col in zip(*record))
            if any(sum(w)%2==0 or any(sum(w[:t])>t*(22-t) for t in range(1,12)) for w in (H,W)):continue
            if pairing(H,required=False) is None or pairing(W,required=False) is None:continue
            data[size]+=1
            if size==8:examples.append(T)
            break
    return data,examples

if __name__=='__main__':print(count(sys.argv[1]))
