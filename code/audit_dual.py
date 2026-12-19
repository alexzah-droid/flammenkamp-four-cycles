"""Cross-check two-area arithmetic, axis profiles, witnesses and case coverage."""
from collections import Counter, defaultdict
from itertools import combinations, permutations,product
from math import factorial
from examples import dual
from identities import all_pairs
from two_areas import signatures,tested
if not __debug__: raise RuntimeError('Assertions must be enabled')

def separate(m):
    # For each parity pair keep only Pareto-minimal attainable (H,W).
    # Independent from the DFS over unordered tables in margins.cpp.
    limit=m*m
    factors=defaultdict(set)
    for h in range(1,2*m):
        for w in range(1,2*m):
            factors[h*w].add((h,w))
    lists={}
    for area,shapes in factors.items():
        tab=[{(0,0):[(0,0)]}]
        for _ in range(m-1):
            candidates=defaultdict(set)
            for entry in tab[-1].values():
                for x,y in entry:
                    for h,w in shapes:
                        u,v=x+h,y+w
                        if u<=limit and v<=limit:
                            candidates[u%2,v%2].add((u,v))
            current=defaultdict(list)
            for tag,values in candidates.items():
                lo=limit+1
                for u,v in sorted(values):
                    if v<lo:
                        current[tag].append((u,v))
                        lo=v
            tab.append(dict(current))
        lists[area]=tab
    def merge(X,Y):
        for (i,j),pairs in X.items():
            other=Y.get(((m-i)%2,(m-j)%2),())
            for x,y in pairs:
                for u,v in other:
                    if x+u>limit:break
                    if y+v<=limit:return True
        return False
    return {(a,b,k) for a,b,k,level in tested(m,signatures(m)) if level==2
            and merge(lists[a][k],lists[b][m-k])}

def exceptional(m):
    """Check all four choices of orientation before translation."""
    options=[(h+m*m//h-2*m,m-h) for h in range(1,m) if m*m%h==0 and m*m//h<2*m]
    if not options:return None
    d,a=min(options)
    p=a+d
    assert 0<d<a<p<m
    def axis(t):return {p:0,-a:p if t else a,-d:d if t else p}
    for u,v in product(range(2),repeat=2):
        pts=set()
        for h,w in [(p,-a),(-a,p),(-d,-d)]:
            x,y=axis(u)[h],axis(v)[w]
            assert (m+h)*(m+w)==((m-d)**2 if h==-d else m*m)
            for i,j in product((x,x+m+h),(y,y+m+w)):
                pts.add((i,j))
        assert len(pts)==12
        assert max(max(Counter(x+s*y for x,y in pts).values()) for s in (-1,1))>=4
    return (m-d)**2,4*(m-p)**2*factorial(m-3),d,a,p

def brute(n):
    axis=[[b-a for a,b in ps] for ps in all_pairs(tuple(range(n)))]
    counts=Counter()
    for x in axis:
        for y in axis:
            for z in permutations(y):
                vals=[h*w for h,w in zip(x,z)]
                if len(set(vals))==2:
                    a,b=min(vals),max(vals)
                    counts[a,b,vals.count(a)]+=1
    return dict(counts)

def verify_dual(folder,checks,records,margin_end=24,geo_end=24):
    for m in range(2,101):exceptional(m)
    center={(m,r) for m in range(3,42) for r in range(1,m) if (m-1)%(2*r)==0}
    assert len(center)==66
    steps=0
    for fields,ps in records('centered.txt'):
        m,r,count,nodes,hits=map(int,fields)
        center.remove((m,r))
        steps+=nodes
        assert not ps and hits==0 and count==1+(m-1)**2//2 and nodes>0
    assert not center and steps==41326309
    exc={(h*w,144) for h in range(1,24) for w in range(1,24) if h*w<144}
    assert len(exc)==98
    exc.update((a,b) for a,b,k,level in tested(12,signatures(12)) if b>144 and k==1 and level==2)
    assert len(exc)==149
    total=0
    for fields,ps in records('exception-24.txt'):
        side,a,b,mask,starts,nodes,hits=map(int,fields)
        exc.remove((a,b))
        assert side==24 and mask==2 and nodes>=starts>0 and not ps and hits==0
        total+=nodes
    assert not exc and total==7555990
    for n in range(4,margin_end+1,2):
        m=n//2
        expected=separate(m)
        tables={}
        masks=defaultdict(int)
        for line in (folder/f'margins-{n}.txt').read_text().splitlines():
            side,a,b,k,bound,num=map(int,line.split())
            assert side==n and bound>0 and 0<=num<=bound
            expected.remove((a,b,k))
            if num:
                tables[a,b,k]=num
                masks[a,b]|=1<<k
        assert not expected
        if n==22:
            assert (len(tables),sum(tables.values()),len(masks))==(32825,30523930,6631)
        if n==24:
            assert (len(tables),sum(tables.values()),len(masks))==(59770,97181001,11024)
        high=exceptional(m)
        actual={a for (a,b,k) in tables if k==1 and b==m*m}
        if high:
            assert max(actual)==high[0] and tables[high[0],m*m,1]==1
        else: assert not actual
        if n<=18:
            other={};sizes={}
            for line in (folder/f'layouts-{n}.txt').read_text().splitlines():
                side,a,b,k,num,amount=map(int,line.split())
                assert n==side and amount>=num>0 and (a,b,k) not in other
                other[a,b,k]=num
                sizes[a,b,k]=amount
            assert other==tables
            if n<=8: assert sizes==brute(n)
            if high: assert sizes[high[0],m*m,1]==high[1]
            if high:
                top,_,d,a,p=high
                L=m-d
                interval={u:v for (u,b,k),v in sizes.items() if b==m*m and k==1 and L*(L-1)<u<top}
                expected_interval={top-d*d:2*(m-a)*(m-p)*factorial(m-2)} if d*d<L else {}
                assert interval==expected_interval
            if n==18: assert sum(sizes.values())==904305325316
        if n>geo_end:continue
        found=set()
        nodes=0
        for fields,ps in records(f'dual-{n}.txt'):
            side,a,b,mask,starts,v,hits=map(int,fields)
            assert side==n and mask==masks.pop((a,b)) and v>=starts>0
            nodes+=v
            for rs in ps:
                areas=[(j-i)*(y-x) for i,j,x,y in rs]
                assert set(areas)=={a,b} and mask>>areas.count(a)&1
                found.add(checks(n,rs))
        assert not masks
        if n==20: assert nodes==445413741
        if n==22: assert nodes==2208427744
        if n==24: assert nodes==18580820646
        assert found=={checks(n,rs) for side,rs in dual if n==side}
        if n<=16:
            boxes=Counter()
            for h in range(1,n):
                for w in range(1,n):boxes[h*w]+=(n-h)*(n-w)
            need=set(combinations(sorted(boxes),2))
            raw=[]
            for fields,ps in records(f'dual-cover-{n}.txt'):
                side,a,b,cand,v,hits=map(int,fields)
                assert n==side and v>0 and cand==boxes[a]+boxes[b]
                need.remove((a,b))
                for rs in ps:
                    key=checks(n,rs)
                    areas={(j-i)*(y-x) for i,j,x,y in rs}
                    assert areas<={a,b}
                    if len(areas)==2:raw.append(key)
            assert not need and set(raw)==found
            assert len(raw)=={4:4,8:12,10:3}.get(n,0)
            print('Exact cover',n,len(raw))
        print('Two areas',n,len(tables),sum(tables.values()),nodes,len(found))
