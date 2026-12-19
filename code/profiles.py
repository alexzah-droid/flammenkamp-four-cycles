"""Counts before forbidding collinear triples, using only the two margin matchings."""
from collections import defaultdict
from functools import lru_cache
from math import isqrt, factorial, prod

def profiles(m,D):
    zero=(0,)*(2*D+1)
    @lru_cache(None)
    def step(mask):
        i=bin(mask).count('1')
        if i==m:return {zero:1}
        counts=defaultdict(int)
        for j in range(max(0,i-D),min(m,i+D+1)):
            if (mask>>j)&1:continue
            u=D+j-i
            for v,num in step(mask|(1<<j)).items():
                counts[v[:u]+(v[u]+1,)+v[u+1:]]+=num
        return counts
    data=step(0)
    step.cache_clear()
    return data

def row(m):
    D=isqrt(m-1)
    data=profiles(m,D)
    assert all(data[v[::-1]]==x and sum(i*a for i,a in enumerate(v))==m*D for v,x in data.items())
    total=sum(x*x*prod(factorial(k) for k in v) for v,x in data.items())
    same=sum(x*x*prod(factorial(k) for k in v) for v,x in data.items()
             if len({abs(i-D) for i,a in enumerate(v) if a})==1)
    assert same==factorial(m)+sum(factorial(m//2)**2 for r in range(1,D+1) if m%(2*r)==0)
    return 2*m,D,len(data),sum(data.values()),total,same
if __name__=='__main__':
    for m in range(1,16):print(*row(m),flush=True)
