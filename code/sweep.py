"""Generate stable logs, with the C++ timing column removed."""
import subprocess
import sys

def jobs(n):
    for h in range(n-1,0,-1):
        for w in range(n-1,0,-1):
            for c in range((n-1-w)//2+1):
                yield h,w,c

def sweep(n,kind,exe):
    mode={'similar':0,'area':2}[kind]
    src=''.join(f'{mode} {h} {w} {c}\n' for h,w,c in jobs(n))
    proc=subprocess.run([exe,str(n)],text=True,capture_output=True,check=True,input=src)
    for row in proc.stdout.splitlines():
        print(row if row.startswith('solution ') else row.rsplit(' ',1)[0])

if __name__=='__main__':
    sweep(int(sys.argv[1]),sys.argv[2],sys.argv[3])
