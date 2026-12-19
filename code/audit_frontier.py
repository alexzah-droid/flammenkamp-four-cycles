"""Recompute the strata from the projection and previous geometric logs.
Use graph traversal, without the arithmetic basis or the v3 rank file.
An optional second argument 'forest' writes the remaining triples to stdout.
"""
from collections import Counter
from pathlib import Path
import sys
from area_graphs import factors
from verify_three import graph_rank, ratios

if not __debug__: raise RuntimeError("Enable assertions")

def read(root, family):
    triples=set()
    for line in (root/(family+'-22.txt')).read_text().splitlines():
        board,a,b,c,*masks,starts,states,hits=map(int,line.split())
        assert board==22 and a<b<c and states>=starts>0 and not hits
        assert (a,b,c) not in triples
        triples.add((a,b,c))
    return triples

def partitions(root, export=False, compare=None):
    outer=Counter()
    f=factors(22)
    dependent=ratios(f)
    old=set().union(*(read(root,family) for family in ('tri','rigid-geo','high-rank','shared')))
    cyclic={1:set(),2:set()}
    counts=Counter()
    removed=Counter()
    prev=(0,0,0)
    with (root/'projection-22.txt').open() as stream:
        for record in stream:
            t=tuple(map(int,record.split()[:3]))
            a,b,c=t
            assert prev<t and a<b<c
            prev=t
            if t in dependent:
                assert t in old
                removed['dependent']+=1
                continue
            if c==441:
                removed['441']+=1
                continue
            if t in old:
                removed['other']+=1
                continue
            r=graph_rank(t,f)
            counts[r]+=1
            if r:cyclic[r].add(t)
            elif c>=400:outer[c]+=1
            elif export:print(*t)
            elif compare is not None:assert next(compare)==f'{a} {b} {c}\n'
    assert outer=={420:4220,400:5892}
    assert counts[0]-sum(outer.values())==473586
    if compare is not None:assert next(compare,None) is None
    assert removed==Counter(dependent=489,other=75,**{'441':5535})
    assert counts=={0:483698,1:942,2:130}
    assert sum(counts.values())+sum(removed.values())==490869
    listed=[tuple(map(int,z.split()[:4])) for z in (root/'frontier-22.txt').read_text().splitlines()]
    assert sorted(listed)==sorted((*t,r) for r in cyclic for t in cyclic[r])
    return cyclic

def audit(file,rank,expected):
    remaining=expected.copy()
    total=0
    roots=0
    last=(0,0,0)
    for line in file.read_text().splitlines():
        n,a,b,c,*masks,starts,states,hits=map(int,line.split())
        assert n==22 and last<(a,b,c) and len(masks)==9 and min(masks)>0
        last=(a,b,c)
        remaining.remove(last)
        pairs={(i,j) for i,m in enumerate(masks,1) for j in range(m.bit_length()) if m&(1<<j)}
        assert pairs=={(i,j) for i in range(1,11) for j in range(1,11) if i+j<11}
        assert states>=starts>0 and hits==0
        total+=states
        roots+=starts
    assert not remaining
    assert (roots,total)=={1:(59164,5237650963),2:(11913,2122885002)}[rank]
    print('rank',rank,'triples',len(expected),'multiplicity vectors',45*len(expected),
          'starts',roots,'states',total,'hits',0)
    return total

def verify(root):
    with (root/'forest-22.txt').open() as records:
        strata=partitions(root,compare=records)
    for r in (2,1):
        audit(root/f'rank{r}-22.txt',r,strata[r])

if __name__=='__main__':
    root=Path(sys.argv[1])
    if len(sys.argv)==2:verify(root)
    elif sys.argv[2]=='forest':partitions(root,True)
    else:
        rank=int(sys.argv[2])
        audit(Path(sys.argv[3]),rank,partitions(root)[rank])
