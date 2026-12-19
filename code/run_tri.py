"""Schedule three-area searches. The input specifies multiplicity pairs (i,j)."""
from collections import defaultdict
from pathlib import Path
import sys,subprocess
from concurrent.futures import ThreadPoolExecutor

def inputs(n,file):
    masks=defaultdict(lambda:[0]*(n//2-2))
    for line in Path(file).read_text().splitlines():
        board,a,b,c,i,j,bound,count=map(int,line.split())
        assert board==n and 0<i and 0<j and i+j<n//2 and a<b<c
        if count:masks[a,b,c][i-1]|=1<<j
    return {t:tuple(z) for t,z in masks.items()}

def run(n,queries,exe,dest,workers):
    folder=Path(dest)
    folder.mkdir(parents=True,exist_ok=True)
    sizes=defaultdict(int)
    for h in range(1,n):
        for w in range(1,n):
            sizes[h*w]+=(n-h)*(n-w)
    tasks=sorted(queries,key=lambda T:-sum(sizes[x] for x in T))
    def worker(i):
        jobs=tasks[i::workers]
        path=folder/f'worker-{i}.log'
        data=''.join(' '.join(map(str,(*T,*queries[T])))+'\n' for T in jobs)
        with path.open('w') as stream:
            subprocess.run([exe,str(n),'3'],input=data,text=True,stdout=stream,check=True)
        return path
    records={}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for path in pool.map(worker,range(workers)):
            pending=''
            for line in path.read_text().splitlines(keepends=True):
                pending+=line
                if line.startswith('solution '):continue
                side,a,b,c,*masks,starts,nodes,hits=map(int,line.split())
                T=a,b,c
                assert side==n and T not in records and queries[T]==tuple(masks)
                records[T]=pending
                pending=''
            assert not pending
    assert queries.keys()==records.keys()
    for T in sorted(records):sys.stdout.write(records[T])

if __name__=='__main__':
    n=int(sys.argv[1])
    run(n,inputs(n,sys.argv[2]),sys.argv[3],sys.argv[4],int(sys.argv[5]))
