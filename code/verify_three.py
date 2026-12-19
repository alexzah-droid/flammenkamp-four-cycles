"""Independent checks for the three-area case logs. No third-party libraries."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
from area_graphs import factors
from examples import three
from connectivity import check as check_connectivity
if not __debug__: raise RuntimeError('Assertions must be enabled')

def valuations(f):
    primes=[p for p in range(2,1+max(h for v in f.values() for h,w in v))
            if all(p%d for d in range(2,p))]
    def value(x,p):
        c=0
        while x%p==0:x//=p;c+=1
        return c
    return {t:tuple(value(t,p) for p in primes) for t in f}

def direction(v):
    d=gcd(*v)
    return tuple(x//d for x in v),d

def ratios(f):
    val=valuations(f)
    data={}
    for a in sorted(f):
        buckets=defaultdict(list)
        for b in sorted(f):
            if b<=a:continue
            u,d=direction([v-w for v,w in zip(val[b],val[a])])
            for t,k in buckets[u]:
                g=gcd(k,d)
                data[a,t,b]=k//g,d//g
            buckets[u].append((b,d))
    return data

def graph_rank(T,f):
    adj=defaultdict(list)
    for t in T:
        for i,j in f[t]:
            adj[i].append(-j);adj[-j].append(i)
    dim=sum(len(f[t]) for t in T)-len(adj)
    while adj:
        todo=[next(iter(adj))]
        dim+=1
        while todo:todo.extend(adj.pop(todo.pop(),()))
    return dim

@lru_cache(maxsize=None)
def pairing(gaps,required=True):
    """Produce actual pairs in increasing order of left endpoints."""
    n=2*len(gaps)
    @lru_cache(maxsize=None)
    def visit(free,rest):
        if not rest:return ()
        i=free[0]
        if rest[0]>free[-1]-i or sum(rest)>sum(free[len(rest):])-sum(free[:len(rest)]):
            return None
        for k,d in enumerate(rest):
            if k and d==rest[k-1]:continue
            j=i+d
            if j not in free:continue
            ans=visit(tuple(t for t in free[1:] if t!=j),rest[:k]+rest[k+1:])
            if ans is not None:return ((i,j),)+ans
        return None
    t=visit(tuple(range(n)),gaps)
    visit.cache_clear()
    if t is None and not required:return None
    assert t is not None and sorted(y for e in t for y in e)==list(range(n))
    assert tuple(sorted((j-i for i,j in t),reverse=True))==gaps
    return t

def read_witnesses(folder):
    expected={}
    for line in (folder/'graphs-22.txt').read_text().splitlines():
        n,a,b,c,p,q,i,j,r=map(int,line.split())
        if r:expected[a,b,c]=j
    counts=Counter()
    witnesses={}
    records=0
    pending={}
    for line in (folder/'ambiguity-22.txt').read_text().splitlines():
        xs=line.split()
        if xs[0]=='witness':
            mode=int(xs[1]);assert mode in (0,1) and mode not in pending and len(xs)==24
            pts=[tuple(map(int,t.split(','))) for t in xs[2:]]
            pending[mode]=(pts[:11],pts[11:])
            continue
        n,a,b,c,tests,nodes,u,v=map(int,xs)
        assert n==22 and tests>=0 and nodes>=0 and set(pending)=={k for k,b in enumerate((u,v)) if b}
        T=(a,b,c)
        j=expected.pop(T)
        assert not v or j
        counts[j,u,v]+=1
        records+=tests
        for mode,(X,Y) in pending.items():
            assert sorted(X)!=sorted(Y)
            P,Q=(Counter(h*w for h,w in z) for z in (X,Y))
            assert set(P)==set(Q)==set(T) and (P!=Q)==bool(mode)
            if mode:assert (P[b]-Q[b])%j==0
            for ax in range(2):
                g=tuple(sorted((t[ax] for t in X),reverse=True))
                assert sorted(t[ax] for t in Y)==sorted(g) and 1<=min(g)<=max(g)<=21
                pairing(g)
        witnesses[T]=(u,v)
        pending={}
    assert not pending and not expected and records==18697
    assert Counter(witnesses.values())==Counter({(1,0):1137,(0,1):134,(1,1):134,(0,0):525})
    summary={j:(counts[j,0,0],counts[j,1,0],counts[j,0,1],counts[j,1,1]) for j in (0,2,3,4,5)}
    assert summary=={0:(387,1135,0,0),2:(131,2,111,110),3:(7,0,15,22),
                     4:(0,0,4,2),5:(0,0,4,0)}
    print('Ambiguity modes (equal counts, unequal counts)',dict(Counter(witnesses.values())))
    return witnesses

def check_graphs(folder):
    # Independent factor-valuation and component computations over all triples.
    n=22;f=factors(n);rat=ratios(f)
    records={};ranks=Counter();groups=Counter()
    for line in (folder/'graphs-22.txt').read_text().splitlines():
        side,a,b,c,p,q,i,j,r=map(int,line.split())
        T=a,b,c
        assert side==n and T not in records and a<b<c
        if j:
            assert rat[T]==(i,j) and p>q>0 and gcd(p,q)==1
            assert b*q**i==a*p**i and c*q**j==a*p**j
        else:assert T not in rat and p==q==i==0 and r>0
        records[T]=r
    for T in combinations(sorted(f),3):
        r=graph_rank(T,f);ranks[r]+=1
        if r or T in rat:assert records.pop(T)==r
        if r:groups[rat.get(T,(0,0))[1]]+=1
    assert not records and len(f)==164 and len(rat)==696
    assert ranks==Counter({0:719834,1:1530,2:362,3:23,4:15})
    assert groups==Counter({0:1522,2:354,3:44,4:6,5:4})
    print('Graphs',sum(ranks.values()),'positive ranks',sum(groups.values()))

def separate_sums(m,f,trips):
    # Dynamic programming over sum pairs, with Pareto pruning in each parity.
    limit=m*m
    def add(X,Y):
        buckets=defaultdict(set)
        for h,w in X:
            for a,b in Y:
                if h+a<=limit and w+b<=limit:
                    buckets[((h+a)%2,(w+b)%2)].add((h+a,w+b))
        tab=[]
        for S in buckets.values():
            ceiling=limit+1
            for x,y in sorted(S):
                if y<ceiling:
                    tab.append((x,y));ceiling=y
        return tab
    lists={}
    for t,pairs in f.items():
        tab=[[(0,0)]]
        for _ in range(m-2):tab.append(add(tab[-1],pairs))
        lists[t]=tab
    def passes(U,V):
        return any(x+a<=limit and y+b<=limit and (x+a)%2==m%2 and (y+b)%2==m%2
                   for x,y in U for a,b in V)
    return {(a,b,c,i,j) for a,b,c in trips for i in range(1,m-1) for j in range(1,m-i)
            if passes(add(lists[a][i],lists[b][j]),lists[c][m-i-j])}

def actual_profiles(n):
    from identities import all_pairs
    return {tuple(sorted(b-a for a,b in pairs)) for pairs in all_pairs(tuple(range(n)))}

def small_tables(n,f,trips):
    # Independent unrestricted enumeration of shape multisets using real gaps.
    valid=actual_profiles(n)
    out=Counter()
    for a,b,c in trips:
        for record in combinations_with_replacement(f[a]+f[b]+f[c],n//2):
            if tuple(sorted(x for x,y in record)) not in valid:continue
            if tuple(sorted(y for x,y in record)) not in valid:continue
            counts=Counter(x*y for x,y in record)
            if len(counts)==3:out[a,b,c,counts[a],counts[b]]+=1
    return out

def audit_margins(n,folder,witnesses):
    m=n//2
    f=factors(n);trips=ratios(f)
    expected=separate_sums(m,f,trips)
    tables={}
    masks=defaultdict(lambda:[0]*(m-2))
    for line in (folder/f'tri-margins-{n}.txt').read_text().splitlines():
        board,a,b,c,i,j,bound,num=map(int,line.split())
        assert n==board and bound>0 and 0<=num<=bound
        expected.remove((a,b,c,i,j))
        if num:
            tables[a,b,c,i,j]=num
            masks[a,b,c][i-1]|=1<<j
    assert not expected
    if n<=12:assert small_tables(n,f,trips)==tables
    if n==22:
        assert (len(trips),len(masks),len(tables),sum(tables.values()))==(696,489,15163,115534684)
        assert all(T in masks for T,k in witnesses.items() if any(k) and T in trips)
    print('Triple profiles',n,len(trips),len(masks),len(tables),sum(tables.values()))
    return masks

def exact_cover(n,folder,records,checks):
    f=factors(n)
    need=set(combinations(sorted(f),3)) if n<=10 else set(ratios(f))
    full=set();dep=set()
    sizes={t:sum((n-i)*(n-j) for i,j in pairs) for t,pairs in f.items()}
    ratios_n=ratios(f)
    for fields,ps in records(f'tri-cover-{n}.txt'):
        side,a,b,c,size,states,hits=map(int,fields)
        T=a,b,c
        need.remove(T)
        assert n==side and size==sum(sizes[x] for x in T) and states>0
        for rs in ps:
            pts=checks(n,rs)
            used={(b-a)*(d-c) for a,b,c,d in rs}
            assert used<=set(T)
            if len(used)==3:
                full.add(pts)
                if T in ratios_n:dep.add(pts)
    assert not need
    assert full=={checks(n,rs) for side,rs in three if n==side}
    return dep

def verify_three(folder,checks,records,through=22):
    check_graphs(folder)
    _,lengths,exceptions=check_connectivity(folder/'graphs-22.txt')
    assert set(exceptions)=={(2,8,16),(2,16,32),(4,8,32),(4,16,32),(8,16,64),
                              (8,16,128),(8,32,64),(12,18,36),(16,32,128),(24,36,72)}
    assert lengths==Counter({(3,3):8,(0,6):4,(4,3):2,(3,4):2,(0,7):2})
    print('Induced cycle test, nonconnecting triples',len(exceptions))
    witnesses=read_witnesses(folder)
    assert all(witnesses[t][0] for t in exceptions)
    projection(10,folder,witnesses)
    extra=projection(22,folder,witnesses)
    assert len(extra)==27
    verify_rigid(extra,folder,records)
    pool={tuple(int(k) for k in row.split()[1:4]) for row in (folder/'graphs-22.txt').read_text().splitlines()
          if int(row.split()[-1])>=3 and int(row.split()[-2])==0}
    assert len(pool)==11 and all(witnesses[t]==(1,0) and t[-1]<441 for t in pool)
    assert not pool.intersection(extra)
    assert all(t in pool or t in ratios(factors(22)) for t in exceptions)
    high_total=0
    for fields,ps in records('high-rank-22.txt'):
        side,a,b,c,*allowed,starts,states,hits=map(int,fields)
        pool.remove((a,b,c))
        assert not hits and not ps and side==22 and states>=starts>0
        assert allowed==[(1<<(11-i))-2 for i in range(1,10)]
        high_total+=states
    assert not pool
    assert high_total==431360829
    from shared import shared
    from fibers import count as fiber_counts
    from frontier import pending
    from area_graphs import basis
    pool=set(shared(folder/'graphs-22.txt'))
    f=factors(22)
    edges=set()
    for line in (folder/'graphs-22.txt').read_text().splitlines():
        n,a,b,c,p,q,i,j,r=map(int,line.split())
        if j or r!=2:continue
        X,Y=[set(U+V) for U,V in basis((a,b,c),None,f,22)]
        if X&Y:edges.add((a,b,c))
    assert pool==edges and len(pool)==55
    overlap_total=0
    for fields,ps in records('shared-22.txt'):
        side,a,b,c,*allowed,starts,states,hits=map(int,fields)
        pool.remove((a,b,c))
        assert not hits and not ps and side==22 and states>=starts>0
        assert allowed==[(1<<(11-i))-2 for i in range(1,10)]
        overlap_total+=states
    assert not pool
    assert overlap_total==970592332
    print('Independent ratios, two intersecting cycles',overlap_total)
    counts,top=fiber_counts(folder/'graphs-22.txt')
    assert counts==Counter({6:91,8:4}) and top==[(6,9,18),(9,12,36),(9,15,45),(9,18,54)]
    ranks,rows=pending(folder)
    assert rows==[tuple(map(int,t.split())) for t in (folder/'frontier-22.txt').read_text().splitlines()]
    assert all(witnesses[t[:3]]==(1,0) for t in rows)
    print('Equality cases',dict(counts),'remaining triples by rank',dict(ranks))
    print('Independent ratios, cycle rank >=3', high_total)
    for n in range(6,through+1,2):
        masks=audit_margins(n,folder,witnesses)
        found=set();nodes=0
        for fields,ps in records(f'tri-{n}.txt'):
            side,a,b,c,*allowed,starts,states,hits=map(int,fields)
            assert n==side and allowed==masks.pop((a,b,c)) and states>=starts>0
            nodes+=states
            for rs in ps:
                areas=Counter((y-x)*(v-u) for x,y,u,v in rs)
                assert set(areas)=={a,b,c} and (allowed[areas[a]-1]>>areas[b])&1
                found.add(checks(n,rs))
        assert not masks
        if n>=20:assert nodes=={20: 428188260, 22: 2397894966}[n]
        assert found==({checks(10,three[1][1])} if n==10 else set())
        if n<=14:assert found==exact_cover(n,folder,records,checks)
        print('Three areas',n,nodes,len(found))

def projection(n,folder,witnesses):
    f=factors(n);bound=n//2
    dep=ratios(f)
    seen=set()
    last=(0,0,0)
    active=set(t for t,x in witnesses.items() if any(x)) if n==22 else set()
    count=0
    certified=set()
    used=set()
    affected={T for T,k in witnesses.items() if not any(k)}
    extra=set()
    frame=0
    if n==22:
        order=tuple(range(n))
        for line in (folder/'certificates-22.txt').read_text().splitlines():
            idx=[ord(ch)-65 for ch in line]
            assert tuple(sorted(idx))==order
            g=tuple(sorted(abs(a-b) for a,b in zip(idx[::2],idx[1::2])))
            assert g not in certified
            certified.add(g)
        assert len(certified)==70165
    if n==10:
        valid=actual_profiles(n)
        # For this check we enumerate multisets separately for each triple,
        # so the least height is independent of the order of its areas.
        possible=set()
        for T in combinations(sorted(f),3):
            for dims in combinations_with_replacement(f[T[0]]+f[T[1]]+f[T[2]],bound):
                if tuple(sorted(x for x,y in dims)) not in valid:continue
                if tuple(sorted(y for x,y in dims)) not in valid:continue
                if len({x*y for x,y in dims})==3:
                    possible.add(T);break
    for line in (folder/f'projection-{n}.txt').open():
        a,b,c,*record=map(int,line.split())
        T=a,b,c
        assert T>last and a<b<c and len(record)==bound
        last=T;count+=1
        H=[];W=[];mask=0
        for code in record:
            q,r=divmod(code,3);h=q+1
            w,rest=divmod(T[r],h)
            assert not rest and 0<h<n and 0<w<n
            mask|=1<<r
            H.append(h);W.append(w)
        assert mask==7
        if n==22:
            for profile in (H,W):
                k=tuple(sorted(profile))
                assert k in certified
                used.add(k)
            if T in affected:extra.add(T)
            if c==441 and T not in dep:
                assert T not in affected
                frame+=1
        else:
            assert tuple(sorted(H)) in valid and tuple(sorted(W)) in valid
        active.discard(T)
        if T in dep:seen.add(T)
        if n==10:possible.remove(T)
    assert not active and (n!=10 or not possible)
    assert seen=={tuple(map(int,t.split()[1:4])) for t in (folder/f'tri-margins-{n}.txt').read_text().splitlines() if int(t.split()[-1])}
    assert count=={10:4176,22:490869}[n] and used==certified
    if n==22:
        assert frame==5535 and len(extra-set(dep))==12
        assert count-frame-len(seen)-len(extra-set(dep))==484833
    print('All triples, axis projection',n,count,len(seen),len(certified))
    return extra


def verify_rigid(extra,folder,records):
    pool=set(extra)
    dep=ratios(factors(22))
    assert len(pool.intersection(dep))==15
    tables=0
    for line in (folder/'rigid-22.txt').read_text().splitlines():
        a,b,c,tried,num=map(int,line.split())
        pool.remove((a,b,c))
        assert tried>=num>0
        tables+=num
    assert not pool
    pool=set(extra)
    states=0
    for fields,ps in records('rigid-geo-22.txt'):
        side,a,b,c,*allowed,starts,v,hits=map(int,fields)
        pool.remove((a,b,c))
        assert side==22 and not hits and not ps and v>=starts>0
        assert allowed==[(1<<(11-i))-2 for i in range(1,10)]
        states+=v
    assert not pool
    assert (tables,states)==(41159,7590692)
    print('Cyclic but unique at fixed realizable margins',tables,states)
