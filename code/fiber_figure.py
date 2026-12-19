"""Lattice points for the sharp fixed-margin bounds of Theorem 20."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def draw():
    dest=Path(__file__).resolve().parents[1]/'figures'/'fibers.pdf'
    c=Canvas(str(dest),pagesize=(460,140),invariant=True)
    c.setTitle('Six and eight tables at fixed margins')
    ink,teal,rust,pale='#10263D','#08685F','#9B3F18','#9AB2BA'
    def label(x,y,t,col=ink,sz=10,bold=False):
        c.setFillColor(HexColor(col))
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',sz)
        c.drawCentredString(x,y,t)
    for x,y,d,areas in [(60,1,0,'6, 8, 24'),(290,2,1,'6, 9, 18')]:
        pts={(s,t) for s in range(3) for t in range(y+1) if s+t>=d}
        label(x+48,125,'Areas '+areas+'   /   '+str(len(pts))+' tables',sz=11,bold=True)
        for t in range(y+1):
            label(x-17,30+t*34,str(t))
        for s in range(3):
            label(x+s*48,13,str(s))
        label(x+115,13,'s',teal,11,True)
        label(x-17,108,'t',teal,11,True)
        for s,t in sorted(pts):
            px=x+s*48
            py=33+t*34
            c.setStrokeColor(HexColor(pale))
            c.setLineWidth(1.4)
            if (s+1,t) in pts:c.line(px,py,px+48,py)
            if (s,t+1) in pts:c.line(px,py,px,py+34)
        for s,t in sorted(pts):
            c.setFillColor(HexColor(teal))
            c.circle(x+48*s,33+34*t,5.4,stroke=0,fill=1)
        if d:
            c.setStrokeColor(HexColor(rust))
            c.setLineWidth(1.8)
            c.line(x-4,29,x+4,37);c.line(x-4,37,x+4,29)
    c.save()

if __name__=='__main__':draw()
