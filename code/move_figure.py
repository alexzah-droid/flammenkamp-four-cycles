"""A pair of examples of margin-preserving changes in the three-area case."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ink='#10263D'
grey='#CAD3DA'
muted='#506578'
colors=('#8B3D12','#12665F','#30478A')
out=Path(__file__).resolve().parents[1]/'figures'
def draw():
    c=Canvas(str(out/'moves.pdf'),pagesize=(460,132),invariant=True)
    c.setTitle('Three-area switches with the same margins')
    def word(x,y,t,size=9,bold=False,tint=ink):
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
        c.setFillColor(HexColor(tint));c.drawCentredString(x,y,str(t))
    def matrix(center,v,areas,sigma):
        scale=23
        for i,h in enumerate(v):
            word(center-47,73-i*scale,h,10,True,muted)
            word(center+(i-1)*scale,94,h,10,True,muted)
            for j,w in enumerate(v):
                k=h*w; chosen=j==sigma[i]
                x=center+(j-1)*scale
                y=76-i*scale
                c.setStrokeColor(HexColor(grey));c.setLineWidth(.4)
                c.setFillColor(HexColor(colors[areas.index(k)] if chosen else '#F2F5F9'))
                c.rect(x-11.5,y-11.5,23,23,stroke=1,fill=1)
                if k in areas:word(x,y-3.5,k,10,chosen,'#FFFFFF' if chosen else muted)
    for x,v,areas,P,Q,title,subtitle in [
        (115,[1,2,3],[2,3,6],[1,2,0],[2,0,1],'(a)   Independent ratios','One of each area on both sides'),
        (345,[1,2,4],[1,4,8],[2,1,0],[0,2,1],'(b)   Powers of two','Three 4s become one 1 and two 8s')]:
        word(x,119,title,11,True)
        matrix(x-49,v,areas,P)
        matrix(x+65,v,areas,Q)
        c.setLineWidth(1)
        c.setStrokeColor(HexColor(ink))
        c.line(x-9,53,x+10,53);c.line(x+10,53,x+6,57);c.line(x+10,53,x+6,49)
        word(x,4,subtitle,9,False,ink)
    c.save()
if __name__=='__main__':draw()
