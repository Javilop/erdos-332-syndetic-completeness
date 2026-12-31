"""Figures for the intersection paper. Reproducible with ReportLab 4.4.9."""
from math import cos, sin, tau
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

INK="#18364C"
SEA="#076860"
GREY="#566978"
GOLD="#AC5113"


def canvas(name,w,h):
    c=Canvas(name+".pdf", pagesize=(w,h), invariant=1, pageCompression=1)
    c.setTitle("Erdos 332 | "+name)
    c.setAuthor("Javi Lopez / Astra (OpenAI Codex)")
    c.setCreator("ReportLab")
    return c


def label(c,x,y,txt,size=11,clr=INK,align=0,bold=False):
    c.setFillColor(HexColor(clr))
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    [c.drawString,c.drawCentredString,c.drawRightString][align](x,y,txt)


def region():
    c=canvas("Region",476,187)
    x,y,a=48,34,132
    c.setLineCap(1)
    c.setLineWidth(1.05)
    c.setStrokeColor(HexColor(SEA))
    c.setFillColor(HexColor("#D4EBE8"))
    p=c.beginPath()
    p.moveTo(x,y)
    p.lineTo(x+a,y+a)
    p.lineTo(x,y+a)
    p.close()
    c.drawPath(p,stroke=1,fill=1)
    c.setStrokeColor(HexColor(INK))
    c.line(x,y,x+1.05*a,y)
    c.line(x,y,x,y+1.06*a)
    label(c,36,y-4,"0",10,GREY,2)
    label(c,36,y+a-4,"1/2",10,GREY,2)
    label(c,x,y-14,"0",10,GREY,1)
    label(c,x+a,y-14,"1/2",10,GREY,1)
    label(c,x+a/2,4,"Disjoint tests",11,INK,1,True)
    c.saveState()
    c.translate(12,104)
    c.rotate(90)
    label(c,0,0,"List",11,INK,1,True)
    c.restoreState()
    label(c,70,133,"Every pair",11,SEA,0,True)
    label(c,70,119,"occurs",11,SEA,0,True)
    for u,v,r,col in [(x,y+a,4.0,GOLD),(x+2*a*2/7,y+2*a/3,3.8,INK),(x,y,2.4,SEA),(x+a,y+a,2.4,SEA)]:
        c.setFillColor(HexColor(col))
        c.circle(u,v,r,stroke=0,fill=1)
    c.setLineWidth(.9)
    c.setStrokeColor(HexColor(GOLD))
    c.line(x+2,y+a+2,x+10,y+a+10)
    c.line(x+10,y+a+10,198,y+a+10)
    c.line(198,y+a+10,214,y+a)
    c.setStrokeColor(HexColor(INK))
    c.line(x+2*a*2/7+4,y+2*a/3,186,101)
    c.line(186,101,214,101)
    label(c,225,162,"Maximum separation",13,GOLD,0,True)
    label(c,225,144,"Any positive lower fraction suffices on",11)
    label(c,225,130,"the disjoint tests. Lists require more than half.",11)
    label(c,225,97,"Wheel on six vertices",13,INK,0,True)
    label(c,225,79,"The thresholds are 2/7 and 1/3.",11)
    label(c,225,49,"On the diagonal",12,SEA,0,True)
    label(c,225,32,"Both kinds of test have the same threshold.",11)
    c.showPage()
    c.save()


def wheel():
    c=canvas("Wheel",460,141)
    for idx,xx in enumerate([77,230,383]):
        coords=[(xx+47*sin(tau*((3*i)%5)/5),77+47*cos(tau*((3*i)%5)/5)) for i in range(5)]+[(xx,77)]
        c.setLineWidth(1.4)
        for i in range(5):
            c.setStrokeColor(HexColor("#698393"))
            c.line(*coords[i],*coords[(i+2)%5])
            c.line(*coords[i],*coords[5])
        for i,(x,y) in enumerate(coords):
            col=SEA if (idx==0 and i in (0,1)) or (idx==1 and i==5) else INK
            if idx<2 and col==INK:col="#ABBDC6"
            c.setFillColor(HexColor(col))
            c.circle(x,y,10 if i==5 else 8.5,stroke=0,fill=1)
            w=('2' if i==5 else '1') if idx==2 else str(i if i<5 else 'c')
            label(c,x,y-3.1,w,9.5,"#FFFFFF",1,True)
        label(c,xx,6,["Rim pair","Centre alone","Weights"][idx],11,INK,1,True)
    c.showPage()
    c.save()


def columns():
    c=canvas("Columns",466,132)
    rows=[(1,0,1),(1,0,0),(1,1,1),(0,0,1)]
    for j in range(3):
        x=72+46*j
        c.setFillColor(HexColor("#E2F2F1" if j!=1 else "#F9EADF"))
        c.roundRect(x-16,9,32,104,8,stroke=0,fill=1)
        label(c,x,118,str([0,3,7][j]),10,INK,1,True)
        label(c,x,16,str(sum(row[j] for row in rows))+"/4",10,SEA if j!=1 else GOLD,1,True)
    for i,row in enumerate(rows):
        y=99-19*i
        label(c,45,y-3.5,"Copy "+str(i+1),10,GREY,2)
        for j,h in enumerate(row):
            x=72+46*j
            col=SEA if j!=1 else GOLD
            c.setStrokeColor(HexColor(col if h else "#798D97"))
            c.setFillColor(HexColor(col if h else "#FFFFFF"))
            c.circle(x,y,4.5,stroke=1,fill=1)
    label(c,218,101,"Four copies of the pattern {0, 3, 7}",12,INK,0,True)
    label(c,218,78,"Each row is a separate translate. A filled dot",11)
    label(c,218,63,"marks an occupied site. The three columns",11)
    label(c,218,48,"give three disjoint samples of size four.",11)
    label(c,218,21,"The lowest reading here is 1/4.",11,GOLD,0,True)
    c.showPage()
    c.save()


def pentagon():
    c=canvas("Pentagon",460,148)
    coords=[(74+53*sin(tau*i/5),83+53*cos(tau*i/5)) for i in range(5)]
    c.setLineCap(1)
    for d,col in [(2,GOLD),(1,SEA)]:
        c.setLineWidth(2.2)
        c.setStrokeColor(HexColor(col))
        for i in range(5):
            c.line(*coords[i],*coords[(i+d)%5])
    for i,(x,y) in enumerate(coords):
        c.setFillColor(HexColor(INK))
        c.circle(x,y,9,stroke=0,fill=1)
        label(c,x,y-3.6,str(i),10,"#FFFFFF",1,True)
    label(c,74,7,"Five vertices",11,INK,1,True)
    label(c,170,113,"A coloring without a one-color triangle",13,INK,0,True)
    label(c,170,88,"Outer cycle",11,SEA,0,True)
    label(c,251,88,"Pairs at distances 1 and 4",11)
    label(c,170,68,"Inner star",11,GOLD,0,True)
    label(c,251,68,"Pairs at distances 2 and 3",11)
    label(c,170,42,"Each color by itself is a five-cycle. The crossing",11)
    label(c,170,27,"points of the star are not vertices.",11)
    c.showPage()
    c.save()


if __name__=="__main__":
    region()
    wheel()
    columns()
    pentagon()
