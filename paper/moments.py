"""Coordinates in Flammenkamp gallery order, up to D4. Run from paper/."""
from itertools import combinations, product
from collections import Counter
import json
if not __debug__: raise RuntimeError("Enable assertions")
with open("gallery.json") as f: gallery=json.load(f)
assert set(map(int,gallery))==set(range(1,16))
total=0
print("id n subsets area bound slack tight_subsets")
for i in range(1,16):
    n,rs=gallery[str(i)]
    D=n-1
    assert len(rs)*2==n
    for j in (0,2):
        assert sorted(x for r in rs for x in r[j:j+2])==list(range(n))
    pts=[p for a,b,c,d in rs for p in product((a,b),(c,d))]
    for (x,y),(u,v),(s,t) in combinations(pts,3):
        assert (u-x)*(t-y)!=(v-y)*(s-x)
    count=tight=0
    for k in range(1,len(rs)+1):
        penalty=k*(k*k+(-1 if k%2 else 2))//6
        bound=sum((n-2*j+1)**2 for j in range(1,k+1))-penalty
        for boxes in combinations(rs,k):
            area=end=0
            P,Q=[],[]
            for a,b,c,d in boxes:
                assert a<b and c<d
                area+=(b-a)*(d-c)
                end+=sum((2*x-D)**2 for x in (a,b,c,d))
                P.extend([a-c,b-d])
                Q.extend([a+d-D,b+c-D])
            assert end==4*area+2*sum(x*x for x in P+Q)
            for L in (P,Q):
                assert max(Counter(L).values())<=2 and sum(x*x for x in L)>=penalty
            assert area<=bound
            q,t=n-2*k,k//2
            inside=sum(k<=x<n-k for box in boxes for x in box)
            loss=0
            for L in (P,Q):
                c=Counter(L)
                loss+=sum((2-c[j])*(t*t-j*j) for j in range(-t,t+1))
                loss+=sum(j*j-t*t for j in L if abs(j)>t)
            assert 2*(bound-area)>=2*q*inside+loss
            if bound-area<q:
                assert inside==0
            tight+=int(area==bound)
            count+=1
    assert count==2**len(rs)-1
    total+=count
    print(i,n,count,area,bound,bound-area,tight)
print("total",total)
