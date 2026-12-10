"""Vector figure from the analytic shear law and independently certified intervals."""
from pathlib import Path
import math
import json
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parents[1]
pdf = canvas.Canvas(str(root / "transition.pdf"), pagesize=(500,174), invariant=1)
pdf.setTitle("Remote rate correction under correlated readout noise")
ink, blue, rust = "#202d39", "#095872", "#aa472c"

def label(x,y,s,size=10,color=ink,font="Helvetica"):
    pdf.setFont(font,size)
    pdf.setFillColor(HexColor(color))
    pdf.drawString(x,y,s)

def line(points, col=ink, width=1):
    pdf.setLineWidth(width)
    pdf.setStrokeColor(HexColor(col))
    p=pdf.beginPath()
    p.moveTo(*points[0])
    for pt in points[1:]: p.lineTo(*pt)
    pdf.drawPath(p)

def point(x,y):
    pdf.setFillColor(HexColor(rust))
    pdf.circle(x,y,2.6,stroke=0,fill=1)

label(10,158,"A   How a remote rate changes separation",11,font="Helvetica-Bold")
label(264,158,"B   Four finite-distance certificates",11,font="Helvetica-Bold")
x0,y0=32,35
X=lambda s:x0+32*s
Y=lambda s:y0+94*s
for y in (0,.5,1):
    line([(x0,Y(y)),(X(6),Y(y))],"#d7dfe2",.45)
    label(10,Y(y)-3,str(y),8)
for x in (0,2,4,6): label(X(x)-2,23,str(x),8)
line([(x0,Y(1)),(x0,y0),(X(6),y0)])
line([(X(c/50),Y((1+max(c/50-2,0)**2)**-.5)) for c in range(301)],blue,2.5)
point(X(4),Y(1/math.sqrt(5)))
label(X(4)+4,Y(1/math.sqrt(5))+6,"1 / sqrt(5)",9,rust)
label(54,5,"Absolute covariance shear |c|",9)
label(33,138,"Sharp / local distance",9)
rows=json.loads((root/"computations/correlated_cubic_results.json").read_text(encoding="utf-8-sig"))
from fractions import Fraction
subset=sorted((row for row in rows["rows"] if row["lambda"]=="1/2" and Fraction(row["h"])>0),
              key=lambda row:-Fraction(row["h"]))
assert len(subset)==4
X2=lambda x:303+20*(x-8)
Y2=lambda y:35+(y-.446)*12000
for y in (.447,.450,.453):
    line([(X2(8),Y2(y)),(X2(16),Y2(y))],"#d7dfe2",.45)
    label(271,Y2(y)-3,f"{y:.3f}",8)
line([(X2(8),137),(X2(8),35),(X2(16),35)])
pts=[]
for row in subset:
    x=-math.log2(float(Fraction(row["h"])))
    lo,hi=row["scaled_distance_times_1e18"]
    assert hi-lo<=1
    pts.append((X2(x),Y2((lo+hi)/2e18)))
    label(X2(x)-3,22,str(round(x)),8)
line(pts,blue,1.4)
for x,y in pts: point(x,y)
line([(X2(8),Y2(1/math.sqrt(5))),(X2(16),Y2(1/math.sqrt(5)))],rust,.8)
label(304,138,"Normalized distance, c = 4",9)
label(306,5,"Query displacement h = 2 to power -j",9)
pdf.showPage()
pdf.save()