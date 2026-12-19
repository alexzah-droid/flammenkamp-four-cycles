"""Vector figures for the exceptional case and the five two-area classes."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from examples import dual
out=Path(__file__).resolve().parents[1]/'figures'
ink='#10263D'
teal='#08776E'
orange='#A7460B'
grey='#CAD3DA'

def board(c,n,rs,x,y,side,forced=False):
    s=side/(n-1)
    X=lambda j:x+j*s
    Y=lambda i:y+side-i*s
    c.setStrokeColor(HexColor(grey));c.setLineWidth(.36)
    for i in range(n):
        c.line(X(0),Y(i),X(n-1),Y(i))
        c.line(X(i),Y(0),X(i),Y(n-1))
    A=min((b-a)*(d-g) for a,b,g,d in rs)
    for a,b,g,d in rs:
        small=(b-a)*(d-g)==A
        c.setStrokeColor(HexColor(orange if small else teal))
        c.setLineWidth(1.75 if small else 1.4)
        c.setDash([3,1.3] if small else [])
        c.rect(X(g),Y(b),s*(d-g),s*(b-a))
    c.setDash([])
    if forced:
        c.setStrokeColor(HexColor(ink))
        c.setLineWidth(1.1)
        c.line(X(0),Y(n-1),X(n-1),Y(0))
        c.setFillColor(HexColor(ink));c.setFont('Helvetica',8)
        for t in (0,2,3,6,8,9,11):
            c.drawCentredString(X(t),Y(0)+7,str(t))
            c.drawRightString(X(0)-7,Y(t)-2.5,str(t))
    for a,b,g,d in rs:
        for i in [a,b]:
            for j in [g,d]:
                c.setFillColor(HexColor(ink))
                c.circle(X(j),Y(i),2.7 if forced else 2.4,stroke=0,fill=1)
                if forced and i+j==n-1:
                    c.setStrokeColor(HexColor(ink))
                    c.circle(X(j),Y(i),5,stroke=1,fill=0)

def text(c,x,y,v,bold=False,size=10,color=ink):
    c.setFillColor(HexColor(color))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.drawString(x,y,v)

def render():
    c=Canvas(str(out/'exception.pdf'),pagesize=(430,163),invariant=True)
    c.setTitle('Four forced points on one diagonal')
    board(c,12,[(0,9,2,6),(2,6,0,9),(3,8,3,8)],27,9,135,True)
    text(c,196,139,'The three forced rectangles',True,12)
    text(c,196,115,'9 × 4   and   4 × 9',True,10,teal)
    text(c,304,115,'Area 36 each')
    text(c,196,98,'5 × 5',True,10,orange)
    text(c,304,98,'Area 25')
    c.setStrokeColor(HexColor(grey));c.setLineWidth(.6)
    c.line(196,82,411,82)
    text(c,196,61,'Four corners on row + column = 11',True,10.5)
    text(c,196,42,'(2, 9)     (3, 8)     (8, 3)     (9, 2)')
    text(c,196,17,'The other three squares are omitted.',False,9)
    c.save()
    c=Canvas(str(out/'dual.pdf'),pagesize=(500,128),invariant=True)
    c.setTitle('Five configurations using two areas')
    for k,(n,rs) in enumerate(dual):
        u=50+100*k
        side=min(78,20*(n-1))
        board(c,n,rs,u-side/2,64-side/2,side)
        c.setFillColor(HexColor(ink));c.setFont('Helvetica-Bold',9)
        c.drawCentredString(u,115,f'({chr(97+k)})    n = {n}')
        vals=[(b-a)*(d-g) for a,b,g,d in rs]
        c.setFont('Helvetica',10)
        c.drawCentredString(u,6,f'{min(vals)}, {max(vals)}    k = {vals.count(min(vals))}')
    c.save()

if __name__=='__main__':render()
