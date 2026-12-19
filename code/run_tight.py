"""Generate the forced-matching cases in increasing (m,r) order."""
import math, subprocess, sys
for m in range(1, int(sys.argv[1])+1):
    for r in range(m//2+1):
        if (r==0 and math.gcd(m,6)==1) or (r and m%(2*r)==0):
            subprocess.run([sys.argv[2],str(m),str(r)],check=True)
