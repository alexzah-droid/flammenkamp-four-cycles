"""Optional comparison with the SVG gallery in the cited four-cycle note."""
from pathlib import Path
import hashlib
import re
import sys
from examples import samples,dual,three
from check import checks
from two_areas import signatures, tested
from collections import Counter

def gallery(file):
    raw=Path(file).read_bytes()
    print('SHA-256',hashlib.sha256(raw).hexdigest())
    html=raw.decode().split('<h2>The fifteen known examples</h2>')[1]
    result={}
    sizes=[]
    for index,svg in enumerate(re.findall(r'<svg .*?</svg>',html,re.S),1):
        n=int(re.search(r'n = (\d+),',svg)[1])
        part=svg.split('<g class="cycle-boxes">')[1].split('</g>')[0]
        rs=[]
        for t in re.findall(r'<rect x="(\d+)" y="(\d+)" width="(\d+)" height="(\d+)"',part):
            i,j,w,h=map(int,t)
            rs.append((i,i+w,j,j+h))
        dots=sorted((int(x),int(y)) for x,y in re.findall(r'<circle cx="(\d+)" cy="(\d+)"',svg))
        assert dots==sorted((x,y) for a,b,c,d in rs for x in (a,b) for y in (c,d))
        key=checks(n,rs)
        assert key not in result
        result[key]=index
        areas=Counter((b-a)*(d-c) for a,b,c,d in rs)
        sizes.append(len(areas))
        if len(areas)==2:
            A,B=sorted(areas)
            m=n//2
            assert (A,B,areas[A],2) in tested(m,signatures(m))
    assert len(result)==15
    mapping=[result[checks(n,rs)] for n,rs in samples]
    print('Positions in source order for panels a through e',mapping)
    print('Number of areas for each diagram',sizes)
    assert mapping==[1,8,2,11,10]
    assert sizes.count(1)==sizes.count(2)==5
    two=[result[checks(n,rs)] for n,rs in dual]
    print('Two-area panels in source order',two)
    assert two==[3,9,15,5,14]
    assert [result[checks(n,rs)] for n,rs in three]==[4,12,13] and sizes.count(3)==3

if __name__=='__main__':gallery(sys.argv[1])
