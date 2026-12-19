"""Check the equality case of the short-side bound by direct perfect matchings."""
import sys
import subprocess

def matchings(m,a,b):
    # Every perfect matching, without assuming the predicted block structure.
    def visit(free,used):
        if not free:
            yield tuple(used)
            return
        i=min(free)
        for j in (i+m-a,i+m+b):
            if j in free:
                yield from visit(free-{i,j},used+[(i,j)])
    yield from visit(set(range(2*m)),[])

def prediction(m,a,b):
    if (m-2*a)%(a+b):return None
    short=[(i,i+m-a) for i in list(range(a))+list(range(m,m+a))]
    mid=[(i,i+m+(b if (i-a)%(a+b)<a else -a)) for i in range(a,m-a)]
    return tuple(sorted(short+mid))

def cases(limit):
    for m in range(1,limit+1):
        for a in range(1,m//2+1):
            if 4*a*a%m:continue
            b=a-4*a*a//m
            if b<0:continue
            predicted=prediction(m,a,b)
            actual=[]
            for pairs in matchings(m,a,b):
                short=sum(y-x==m-a for x,y in pairs)
                assert 2*short<=m
                if 2*short==m:actual.append(pairs)
            assert actual==([predicted] if predicted else [])
            yield m,a,b,predicted

if __name__=='__main__':
    for m,a,b,pairs in cases(int(sys.argv[1])):
        if pairs:
            src=''.join(f'{x} {y}\n' for x,y in pairs)
            subprocess.run([sys.argv[2],str(m),str(a)],input=src,text=True,check=True)
