"""Draw the chordless cycle in the proof of the connectivity criterion."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def draw():
    filename=Path(__file__).resolve().parents[1]/'figures'/'cycle.pdf'
    c=Canvas(str(filename),pagesize=(460,118),invariant=True)
    c.setTitle('Two matchings of a twelve-cycle for areas 12, 18 and 36')
    teal='#08685F'
    rust='#A84116'
    ink='#10263D'
    pale='#E4EEF3'
    h=[9,3,2,4,12,18]
    w=[4,6,9,3,1,2]
    allowed={(i,j) for i in h for j in w if i*j in (12,18,36)}
    assert allowed=={(i,y) for k,i in enumerate(h) for y in [w[k],w[k-1]]}
    values=[v for p in zip(h,w) for v in p]
    points=[(35+78*i,98) for i in range(6)]+[(35+78*i,20) for i in reversed(range(6))]
    def text(x,y,label,sz=10,col=ink,bold=True):
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',sz)
        c.setFillColor(HexColor(col))
        c.drawCentredString(x,y,label)
    for k,(x,y) in enumerate(points):
        u,v=points[(k+1)%12]
        color=teal if k%2==0 else rust
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(2)
        c.setDash([5,3] if k%2 else [])
        c.line(x,y,u,v)
        text((x+u)/2+(18 if k==5 else -18 if k==11 else 0),
             (y+v)/2+(-3 if x==u else -15 if k<5 else 8),
             str(values[k]*values[(k+1)%12]),10,color,False)
    c.setDash([])
    c.setLineWidth(1)
    for k,(x,y) in enumerate(points):
        c.setStrokeColor(HexColor(ink))
        c.setFillColor(HexColor(ink if k%2==0 else pale))
        if k%2==0:c.circle(x,y,13,fill=1)
        else:c.rect(x-12,y-12,24,24,fill=1)
        text(x,y-3.5,str(values[k]),11,ink if k%2 else '#FFFFFF')
    text(230,55,'Circles give heights. Squares give widths.',11,ink,False)
    c.save()

if __name__=='__main__':draw()
