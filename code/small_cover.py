"""Recheck the eight smallest placement sets per rank by exact cover."""
from collections import Counter
from pathlib import Path
import sys
if not __debug__: raise RuntimeError("Enable assertions")

def sample(root):
    counts=Counter()
    for h in range(1,22):
        for w in range(1,22):counts[h*w]+=(22-h)*(22-w)
    tasks={1:[],2:[]}
    for line in (root/'frontier-22.txt').read_text().splitlines():
        a,b,c,r,*_=map(int,line.split())
        tasks[r].append((counts[a]+counts[b]+counts[c],a,b,c))
    for r in (2,1):
        for size,a,b,c in sorted(tasks[r])[:8]:yield r,size,(a,b,c)

def verify(root):
    stats=Counter()
    lines=(root/'cyclic-cover-22.txt').read_text().splitlines()
    assert len(lines)==16
    for (r,size,T),line in zip(sample(root),lines):
        side,a,b,c,boxes,states,hits=map(int,line.split())
        assert side==22 and (a,b,c)==T and boxes==size and states>0 and hits==0
        stats[r]+=states
    assert stats=={2:3675578,1:30716}
    print('Independent cover, eight triples per rank',dict(stats))

if __name__=='__main__':
    for r,size,t in sample(Path(sys.argv[1])):print(*t)
