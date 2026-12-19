"""Run one stratum of the v3 frontier with all 45 positive count triples."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys

def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source',type=Path,help='directory containing v3 code/ and results/')
    cli.add_argument('engine',type=Path)
    cli.add_argument('work',type=Path,help='new worker-log directory')
    cli.add_argument('rank',type=int,choices=[1,2])
    cli.add_argument('workers',type=int)
    args=cli.parse_args()
    assert args.workers>0
    sys.path.insert(0,str((args.source/'code').resolve()))
    from run_tri import run
    data=(args.source/'results'/'frontier-22.txt').read_bytes()
    assert sha256(data).hexdigest()=='3a91e5c4982034b3a87782a67060e2c7422705a97391a9de9c70500d37f49897'
    rows=[tuple(map(int,s.split())) for s in data.splitlines()]
    masks=tuple(sum(1<<j for j in range(1,11-i)) for i in range(1,10))
    assert sum(bin(t).count('1') for t in masks)==45
    queries={row[:3]:masks for row in rows if row[3]==args.rank}
    assert len(queries)=={1:942,2:130}[args.rank]
    args.work.mkdir(parents=True,exist_ok=False)
    run(22,queries,str(args.engine.resolve()),args.work,args.workers)

if __name__=='__main__':main()
