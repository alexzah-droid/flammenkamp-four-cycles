"""A short deterministic replay of selected boundary cases on both geometries."""
from pathlib import Path
import subprocess,sys
if not __debug__:raise RuntimeError('Assertions must be enabled')

def replay(source,keys,command):
    records={}
    for s in source.read_text().splitlines():
        if s.startswith('solution '):continue
        row=list(map(int,s.split()))
        key=tuple(row[1:1+len(keys[0])])
        if key in keys:
            assert row[-1]==0 and key not in records
            records[key]=s
    requested=''.join(' '.join(records[k].split()[1:-3])+'\n' for k in keys)
    expected=''.join(records[k]+'\n' for k in keys)
    got=subprocess.run(command,input=requested,text=True,capture_output=True,check=True)
    assert got.stdout==expected
    print(command,len(records),'cases',sum(int(s.split()[-2]) for s in records.values()),'states',flush=True)

if __name__=='__main__':
    r,b=map(Path,sys.argv[1:])
    pairs=[(30,75),(24,209),(24,50),(24,204),(6,75),(30,240)]
    triples=[(1,2,16),(9,18,288),(6,96,192),(12,108,324),(1,8,32),(8,28,98)]
    for name in ('engine','engine_scalar','dual'):
        replay(r/'dual-24.txt',pairs,[str(b/name),'24'])
        if name!='dual':replay(r/'tri-22.txt',triples,[str(b/name),'22','3'])
