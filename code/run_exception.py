"""One exceptional smaller area against 11 rectangles of area at least 144."""
import subprocess
import sys
from two_areas import signatures,tested
n=24
areas=sorted({h*w for h in range(1,n) for w in range(1,n) if h*w<144})
query=''.join(f'{a} 144 2\n' for a in areas)
# Above 144 apply the arithmetic sum and parity tests only.
query+=''.join(f'{a} {b} 2\n' for a,b,k,level in tested(12,signatures(12))
               if k==1 and b>144 and level==2)
subprocess.run([sys.argv[1],str(n)],text=True,input=query,check=True)
