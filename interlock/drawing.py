"""Rebuild the vector diagram of the two-list example with ReportLab 4.4.9."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

canvas = Canvas(str(Path(__file__).with_name('mergers.pdf')), pagesize=(460, 137), invariant=1)
canvas.setAuthor('Javi Lopez')
canvas.setTitle('Three rounds of joins at budget two')
ink, blue, teal, mist, soft = '#18314D', '#255382', '#006660', '#D6E4E6', '#F3F7F9'
def line(x1, y1, x2, y2, color, w=1):
    canvas.setStrokeColor(HexColor(color))
    canvas.setLineWidth(w)
    canvas.line(x1, y1, x2, y2)
def label(x, y, msg, color=ink, size=11, weight=False):
    canvas.setFillColor(HexColor(color))
    canvas.setFont('Helvetica-Bold' if weight else 'Helvetica', size)
    canvas.drawCentredString(x, y, msg)
def xp(i):
    return 102 + 16*i
def bar(i, j, y, color):
    line(xp(i), y, xp(j), y, color, 3.2)
canvas.setFillColor(HexColor(soft))
canvas.roundRect(0,0,460,137,6,stroke=0,fill=1)
label(40,117,'JOIN',ink,9,True)
label(xp(2),117,'Y',blue,10,True)
label(xp(16),117,'X',teal,10,True)
label(xp(7.5),117,'opening 7',ink,10)
for x in (0,4,11,13,19,21):
    line(xp(x),16,xp(x),94,mist,0.65)
    label(xp(x),97,str(x),ink,10,True)
for level, (caption, y) in enumerate([('2 and 2',75),('4',48),('6',21)]):
    label(40,y-3.5,caption,ink,11,True)
    line(86,y,445,y,mist)
    bar(11,13,y,teal)
    bar(19,21,y,teal)
    if level >= 1:
        bar(0,4,y,blue)
    if level >= 2:
        bar(13,19,y,teal)
    for x in (0,4,11,13,19,21):
        canvas.setFillColor(HexColor(blue if x<5 else teal))
        canvas.circle(xp(x),y,4,stroke=0,fill=1)
line(74,9,74,128,mist)
canvas.showPage()
canvas.save()
