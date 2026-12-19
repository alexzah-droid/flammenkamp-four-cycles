"""Audit the entire high-area batch, independently enumerating its boxes.
Also supply deterministic inputs for the unanchored exact-cover program.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Assertions must be enabled')

def cases():
    placements=Counter()
    large=set()
    for a,b in combinations(range(22),2):
        for c,d in combinations(range(22),2):
            u=(b-a)*(d-c)
            placements[u]+=1
            if u>399:
                h,w=sorted((b-a,d-c))
                assert min(a,21-b)==min(c,21-d)==0
                assert (h,w) in ((20,20),(20,21),(21,21))
                large.add(u)
    assert large=={400,420,441}
    assert [placements[x] for x in sorted(large)]==[4,4,1]
    pool={c:[] for c in large}
    for a,b,c in combinations(sorted(placements),3):
        if c in large:pool[c].append((placements[a]+placements[b]+placements[c],a,b,c))
    return pool

def sample(pool):
    for c in sorted(pool):
        group=sorted(pool[c])
        # Include the extremes and the quartiles for each value of C.
        for k in range(5):yield group[k*(len(group)-1)//4]

def check_batch(root,pool):
    expected={(a,b,c) for rows in pool.values() for _,a,b,c in rows}
    states=Counter()
    last=(0,0,0)
    for line in (root/'outer-22.txt').read_text().splitlines():
        board,a,b,c,nodes,hits=map(int,line.split())
        assert last<(a,b,c) and board==22 and nodes>=1 and hits==0
        last=(a,b,c)
        expected.remove(last)
        states[c]+=nodes
    assert states=={400:29627663,420:86499394,441:23106184}
    assert not expected
    for c in sorted(pool):print('Maximum area',c,'triples',len(pool[c]),'states',states[c])

def verify(root):
    pool=cases()
    check_batch(root,pool)
    lines=(root/'outer-cover-22.txt').read_text().splitlines()
    assert len(lines)==15
    totals=Counter()
    for s,record in zip(lines,sample(pool)):
        n,a,b,c,boxes,states,hits=map(int,s.split())
        assert n==22 and (boxes,a,b,c)==record and states>=1 and hits==0
        totals[c]+=states
    assert totals=={400:45212036,420:46555252,441:45291774}
    print('Independent unanchored cover, five triples per area',dict(totals))

if __name__=='__main__':
    if len(sys.argv)>1:verify(Path(sys.argv[1]))
    else:
        for _,a,b,c in sample(cases()):print(a,b,c)
