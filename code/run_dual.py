"""Schedule exhaustive two-area searches from the margin log, heaviest first."""
import sys
import subprocess
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

def inputs(n,source):
    allowed=defaultdict(int)
    for line in Path(source).read_text().splitlines():
        board,a,b,k,bound,count=map(int,line.split())
        assert board==n and 0<k<n//2 and a<b
        if count:allowed[a,b]|=1<<k
    return dict(allowed)

def work(n,queries,exe,dest,workers):
    folder=Path(dest)
    folder.mkdir(exist_ok=True,parents=True)
    sizes=defaultdict(int)
    for h in range(1,n):
        for w in range(1,n):
            sizes[h*w]+=(n-h)*(n-w)
    tasks=sorted(queries,key=lambda pair:-(sizes[pair[0]]+sizes[pair[1]]))
    def run(i):
        jobs=tasks[i::workers]
        filename=folder/f'worker-{i}.log'
        data=''.join(f'{a} {b} {queries[a,b]}\n' for a,b in jobs)
        with filename.open('w') as stream:
            subprocess.run([exe,str(n)],text=True,input=data,stdout=stream,check=True)
        return filename
    results={}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for filename in pool.map(run,range(workers)):
            current=''
            for line in filename.read_text().splitlines(keepends=True):
                current+=line
                if line.startswith('solution '):continue
                side,a,b,mask,starts,nodes,hits=map(int,line.split())
                assert side==n and queries[a,b]==mask and (a,b) not in results
                results[a,b]=current
                current=''
            assert not current
    assert queries.keys()==results.keys()
    for pair in sorted(queries):sys.stdout.write(results[pair])

if __name__=='__main__':
    n=int(sys.argv[1])
    work(n,inputs(n,sys.argv[2]),sys.argv[3],sys.argv[4],int(sys.argv[5]))
