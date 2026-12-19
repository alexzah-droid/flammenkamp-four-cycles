"""Audit the recorded data and recompute every witness by integer determinants.
Run with ordinary python3 (not -O). No external Python dependencies."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import sys
from profiles import row
from examples import samples
from identities import check_identities
from band import cases
from two_areas import counts
from audit_dual import verify_dual
from verify_three import verify_three
if not __debug__: raise RuntimeError('Assertions must be enabled')
root=Path(__file__).resolve().parents[1]
folder=Path(sys.argv[1]) if len(sys.argv)>1 else root/'results'

def unpack(line):
    return [tuple(map(int,t.split(','))) for t in line.split()[1:]]

def checks(n,rs):
    assert len(rs)==n//2
    for cols in (False,True):
        assert sorted(u for r in rs for u in r[2*cols:2*cols+2])==list(range(n))
    assert all(a<b and c<d for a,b,c,d in rs)
    ps=[(x,y) for a,b,c,d in rs for x in [a,b] for y in [c,d]]
    for (a,b),(c,d),(e,f) in combinations(ps,3):
        assert (a-e)*(d-f)!=(c-e)*(b-f)
    return min(tuple(sorted((n-1-i if s else i,n-1-j if t else j)
                          for x,y in ps for i,j in [(y,x) if flip else (x,y)]))
               for flip in range(2) for s in range(2) for t in range(2))

def group(kind,h,w):
    if kind=='area':return h*w,0
    return min(h,w)//gcd(h,w),max(h,w)//gcd(h,w)

def records(name):
    pending=[]
    for line in (folder/name).read_text().splitlines():
        if line.startswith('solution '): pending.append(unpack(line))
        else:
            assert len(pending)==int(line.split()[-1])
            yield line.split(),pending
            pending=[]
    assert not pending

def sweep(n,kind):
    expected={(h,w,c) for h in range(1,n) for w in range(1,n) for c in range(n-w) if 2*c+w<n}
    found=set()
    nodes=0
    for fields,ps in records(f'{kind}-{n}.txt'):
        assert fields[0]=='done'
        h,w,c,v,hits=map(int,fields[1:])
        assert v>=1
        nodes+=v
        expected.remove((h,w,c))
        for rs in ps:
            assert rs[0]==(0,h,c,c+w)
            assert all(group(kind,b-a,d-e)==group(kind,h,w) for a,b,e,d in rs)
            found.add(checks(n,rs))
    assert not expected
    return found,nodes

def cover(n):
    groups=Counter()
    for h in range(1,n):
        for w in range(1,n):
            for kind in ('area','ratio'):
                groups[(kind,)+group(kind,h,w)]+=(n-h)*(n-w)
    found={'area':set(),'ratio':set()}
    raw=Counter()
    states=Counter()
    for fields,ps in records(f'cover-{n}.txt'):
        k=fields[0]
        nn,x,y,boxes,v,count=map(int,fields[1:])
        assert n==nn and v>0 and boxes==groups.pop((k,x,y))
        states[k]+=v
        raw[k]+=len(ps)
        for rs in ps:
            assert all(group(k,b-a,d-c)==(x,y) for a,b,c,d in rs)
            found[k].add(checks(n,rs))
    assert not groups
    assert raw['area']==raw['ratio']=={2:1,4:5,8:4}.get(n,0)
    if n in [20,22]:
        assert (states['area'],states['ratio'])=={20:(2505714,8333891),22:(10822600,44337630)}[n]
    assert found['area']==found['ratio']
    return found['area']

def verify(maxside,maxtight):
    known={}
    for n in range(2,maxside+1,2):
        A,a=sweep(n,'area')
        R,b=sweep(n,'similar')
        assert A==R
        if n<=22:assert A==cover(n)
        assert len(A)=={2:1,4:2,8:2}.get(n,0)
        assert A=={checks(n,rs) for side,rs in samples if side==n}
        if n>=20:assert (a,b)=={20:(1708223,5168528),22:(7103623,26836711),24:(36871075,191057156)}[n]
        known[n]=A
        print(n,a,b,len(A))
    seen=set()
    for fields,ps in records('mixed.txt'):
        n,k,v,hits=map(int,fields)
        m=n//2
        assert n not in seen and v>0 and k==sum((m-abs(d))**2 for d in range(-m,m+1) if d*d<m)
        seen.add(n)
        if n==30: assert v==611264
        for rs in ps:
            assert all((b-a)*(d-c)>m*(m-1) for a,b,c,d in rs)
            assert checks(n,rs) in known.get(n,set())
        assert hits==int(n in (2,4))
    assert seen==set(range(2,31,2))
    todo={(m,r) for m in range(1,maxtight+1) for r in range(m//2+1)
          if (m%(2*r)==0 if r else gcd(6,m)==1)}
    assert len(todo)==55
    for fields,ps in records('tight.txt'):
        m,r,k,v,hits=map(int,fields)
        todo.remove((m,r))
        if m==29: assert v==405283002
        assert k==m*m//(2 if r else 1) and v>0
        for rs in ps:
            assert all(sorted([b-a,d-c])==[m-r,m+r] for a,b,c,d in rs)
            assert checks(2*m,rs) in known.get(2*m,set())
        assert hits=={(1,0):1,(2,1):1,(4,2):2}.get((m,r),0)
    assert not todo
    edge={(m,a) for m,a,b,match in cases(maxtight) if match}
    assert edge=={(4*a,a) for a in range(1,8)}|{(16,2),(18,3)}
    for fields,ps in records('edge.txt'):
        m,a,k,v,hits=map(int,fields)
        edge.remove((m,a))
        assert k==m*m//2 and v>0 and hits==0 and not ps
    assert not edge
    check_identities()
    assert counts(11)==(22,164,133660,59461,40569)
    assert [tuple(map(int,s.split())) for s in (folder/'profiles.txt').read_text().splitlines()]==[row(m) for m in range(1,16)]
    verify_dual(folder,checks,records)
    verify_three(folder,checks,records)
    import audit_frontier,small_cover,pooled,same_totals,outer_audit
    audit_frontier.verify(folder)
    small_cover.verify(folder)
    pooled.verify(folder)
    same_totals.verify(folder)
    outer_audit.verify(folder)
    print('All witness, coverage and table checks passed.')

if __name__=='__main__':verify(24,30)
