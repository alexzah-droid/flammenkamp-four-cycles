"""Generate all triples through side ten and all dependent triples thereafter."""
from itertools import combinations
from area_graphs import factors
from verify_three import ratios
import sys
n=int(sys.argv[1])
f=factors(n)
for t in (combinations(sorted(f),3) if n<=10 else sorted(ratios(f))):
    print(*t)
