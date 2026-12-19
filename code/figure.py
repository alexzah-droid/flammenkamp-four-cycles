"""Generate the manuscript's vector plate with ReportLab."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
D=Path(__file__).resolve().parents[1]
from examples import samples
canvas=Canvas(str(D/'figures'/'classes.pdf'),pagesize=(490,128),invariant=True)
canvas.setTitle('Five four-cycle configurations')
for k,(n,rs) in enumerate(samples):
    u=49+98*k
    s=min(23,78/(n-1))
    X=lambda a:u+(a-(n-1)/2)*s
    Y=lambda a:67+((n-1)/2-a)*s
    canvas.setStrokeColor(HexColor('#C1CBD3'))
    canvas.setLineWidth(.38)
    for i in range(n):
        canvas.line(X(0),Y(i),X(n-1),Y(i))
        canvas.line(X(i),Y(0),X(i),Y(n-1))
    canvas.setStrokeColor(HexColor('#147776'))
    canvas.setLineWidth(1.45)
    for a,b,c,d in rs:canvas.rect(X(c),Y(b),s*(d-c),s*(b-a))
    canvas.setFillColor(HexColor('#10263D'))
    for a,b,c,d in rs:
        for i in [a,b]:
            for j in [c,d]:canvas.circle(X(j),Y(i),2.6,stroke=0,fill=1)
    canvas.setFont('Helvetica-Bold',9)
    canvas.drawCentredString(u,115,f'({chr(97+k)})')
    canvas.setFont('Helvetica',10)
    a,b,c,d=rs[0]
    h,w=sorted((b-a,d-c))
    canvas.drawCentredString(u,8,f'n = {n}    {h} × {w}')
canvas.save()
