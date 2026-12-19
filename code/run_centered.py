"""Generate all nonzero forced offsets for a central unit square."""
import subprocess
import sys
for m in range(3,int(sys.argv[1])+1,2):
    for r in range(1,(m-1)//2+1):
        if (m-1)%(2*r)==0:
            subprocess.run([sys.argv[2],str(m),str(r)],check=True)
