"""Direct search for any three areas with C > 399, without axis filtering."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess,sys
from concurrent.futures import ThreadPoolExecutor

if not __debug__:raise RuntimeError('Assertions must be enabled')

def tasks():
    sizes=Counter()
    for i in range(1,22):
        for j in range(1,22):sizes[i*j]+=(22-i)*(22-j)
    assert len(sizes)==164 and sorted(k for k in sizes if k>399)==[400,420,441]
    jobs=[]
    for c in (400,420,441):
        h,w=(21,21) if c==441 else (20,c//20)
        boxes={(i,i+h,j,j+w) for i in (0,21-h) for j in (0,21-w)}
        boxes.update((x,y,i,j) for i,j,x,y in list(boxes))
        assert len(boxes)==sizes[c] and h*w==c
        jobs.extend((a,b,c) for a,b in combinations(sorted(k for k in sizes if k<c),2))
    assert len(jobs)==39124
    return sorted(jobs,key=lambda t:-sum(sizes[x] for x in t))

def run(exe,folder,workers):
    folder.mkdir(exist_ok=False,parents=True)
    jobs=tasks()
    def worker(i):
        todo=jobs[i::workers]
        path=folder/f'worker-{i}.log'
        data=''.join(f'{a} {b} {c}\n' for a,b,c in todo)
        with path.open('w') as stream:
            subprocess.run([exe],input=data,text=True,stdout=stream,check=True)
        return path
    records={}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for i,path in enumerate(pool.map(worker,range(workers))):
            pending=''
            it=iter(jobs[i::workers])
            for s in path.read_text().splitlines(keepends=True):
                pending+=s
                if s.startswith('solution '):continue
                side,a,b,c,nodes,hits=map(int,s.split())
                assert side==22 and (a,b,c)==next(it) and nodes>0
                records[a,b,c]=pending
                pending=''
            assert not pending and next(it,None) is None
    assert set(records)==set(jobs)
    for t in sorted(records):sys.stdout.write(records[t])

if __name__=='__main__':run(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]))
