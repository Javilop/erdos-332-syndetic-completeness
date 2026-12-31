"""Figures for the one-bit observation paper. ReportLab 4.4.9."""
from math import hypot
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

INK = "#14334B"
BLUE = "#255E88"
TEAL = "#00685D"
GOLD = "#A04E0F"
GRAY = "#516574"


def canvas(name, w, h):
    c = Canvas(name+".pdf", pagesize=(w,h), invariant=1, pageCompression=1)
    c.setTitle("Erdos 332 | "+name)
    c.setAuthor("Javi Lopez / Astra (OpenAI Codex)")
    c.setCreator("ReportLab")
    return c


def label(c,x,y,txt,size=11,clr=INK,align=0,bold=False):
    c.setFillColor(HexColor(clr))
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    [c.drawString,c.drawCentredString,c.drawRightString][align](x,y,txt)


def arrow(c,x,y,a,b,clr=GRAY):
    c.setStrokeColor(HexColor(clr))
    c.setLineWidth(1.35)
    d=hypot(a-x,b-y)
    u,v=(a-x)/d,(b-y)/d
    c.line(x,y,a-1.6*u,b-1.6*v)
    path=c.beginPath()
    path.moveTo(a,b)
    path.lineTo(a-6*u-3*v,b-6*v+3*u)
    path.lineTo(a-6*u+3*v,b-6*v-3*u)
    path.close()
    c.setFillColor(HexColor(clr))
    c.drawPath(path,stroke=0,fill=1)


def box(c,x,y,w,h,top,bot,clr,fill):
    c.setLineWidth(1)
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(clr))
    c.roundRect(x,y,w,h,4,fill=1)
    label(c,x+w/2,y+h/2+3,top,11,clr,1,True)
    label(c,x+w/2,y+h/2-11,bot,10.5,INK,1)


def observer():
    c=canvas("Observer",472,142)
    box(c,2,86,127,45,"Proposal","fixed before A",BLUE,"#EEF5FA")
    box(c,2,11,127,45,"Reserve","fixed before A",BLUE,"#EEF5FA")
    box(c,199,50,109,45,"Record switch","uses past bits",INK,"#F5F6F6")
    box(c,347,50,121,45,"Displayed panel","score on any B",TEAL,"#E7F5F2")
    arrow(c,129,106,197,86,BLUE)
    arrow(c,129,32,197,59,BLUE)
    arrow(c,254,123,254,97,GOLD)
    label(c,254,130,"One comparison bit from A",11,GOLD,1,True)
    arrow(c,308,73,345,73,TEAL)
    label(c,335,23,"Every feedback stream is sound.",11,INK,1,True)
    label(c,335,9,"Truthful feedback attains the best score on A.",10.5,GRAY,1)
    c.save()


def cells():
    c=canvas("Thresholds",470,140)
    label(c,3,121,"One copy for a set of multiples of three",12,INK,0,True)
    label(c,465,121,"8 of 12 sites",12,TEAL,2,True)
    for i,(tag,x,y) in enumerate(zip(("free","gap 4","gap 5","gap 6","gap 7","gap 8"),
            (3,12,18,24,33,42),(9,16,23,30,40,50),strict=True)):
        cx=39+78*i
        c.setStrokeColor(HexColor("#A8B9C1"))
        c.setLineWidth(1.3)
        c.line(cx-15,79,cx+15,79)
        label(c,cx,98,tag,10.5,GRAY,1)
        for u,v in ((cx-15,x),(cx+15,y)):
            c.setFillColor(HexColor(TEAL if v%3==0 else "#FFFFFF"))
            c.setStrokeColor(HexColor(TEAL if v%3==0 else GRAY))
            c.circle(u,79,6,fill=1)
            label(c,u,56,str(v),11,INK,1,True)
        if i:
            c.setStrokeColor(HexColor("#DEE5EA"))
            c.setLineWidth(.9)
            c.line(cx-39,53,cx-39,106)
    label(c,3,29,"A filled site is a hit. The labels give the sites. The drawing is schematic.",10.3,GRAY)
    label(c,3,11,"The five prescribed pairs pay six hits. The free pair supplies the other two.",11,INK,0,True)
    c.save()


if __name__=="__main__":
    observer()
    cells()
