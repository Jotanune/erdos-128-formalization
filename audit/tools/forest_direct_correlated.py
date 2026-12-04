"""Candidate direct-moment tests sharing the three raw cut coordinates and an unfrozen threshold."""
import json
from hashlib import sha256
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from forest_direct_subdivision import residual
from forest_subdivision_batches import FOLDER
from forest_joint_panels import PACKAGE,BASE,LOW,T,I,ALPHA
from forest_correlated_panels import jets
from forest_direct_certificates import checks,down,up
from forest_guard_boxes import psi
from zipfile import ZipFile

PREFIX=BASE/"build/forest-direct-cor"
def remaining():
    split={r["event"] for p in FOLDER.glob("*.json") for r in json.loads(p.read_bytes())["rows"]}
    assert len(split)==13130
    rows=[(e,b) for e,t,b in residual() if t=="momentos_directos" and e not in split]
    assert len(rows)==9064
    with ZipFile(PACKAGE) as z: events=json.loads(z.read("forest.json"))["events"]
    for e,b in rows:yield e,b,events[e-1]

def candidate(region):
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=region
    if xl<F(3,8):return "left_root",None
    Box,make=jets()
    ranges=[Box(xl,xh),Box(zl,zh),Box(ll,lh)]
    C=make([(a.hi-a.lo)/2 for a in ranges])
    x,z,L=[C.variable(v,k) for k,v in enumerate(ranges)]
    τ=C(Box(LOW,T)); y=1-x;y2=y**2;p=1/(2*y); q=1-p; h=x/y;xy=x*y
    j=(1-z)*4*τ*y2+z*(I+x*(F(1,2)-x)/2-τ)
    mu=j/y2;r=2*mu;s=(j-τ)/(y2*q);sigma=(j*(1-2*q)-τ)/(y2*q)
    price0=(τ-ih+j)/(y2*q);delta=h/2-price0
    peak=min(F(3197,20000),ih+xh*(1-xh)*lh)
    slope=min(((h*L+(j-τ)/y2-price0)/p).hi,(((peak-ih)/y2+mu-price0-4*τ*p*p)/p).hi)
    rlo=down(r.lo);D=up(ALPHA/(2*y.lo))
    a=down((4*(r-q)-(s-8*τ*p)).lo);b=up((r*sigma).hi)
    Q=up(q.hi);lo=down(max(0,(q-r).lo));high=Q
    if Q<=D:
        high=up(min(Q,max(F(0),(q*(1-r/D)).hi)))
    curv=4+4*LOW;k=4*LOW
    if lo>high:return "empty_range",None
    v=max(lo,min(high,-a/(2*curv)))
    if curv*v*v+a*v>b:return "empty_parabola",None
    l,u=v,high
    if 2*curv*high+a>=0 and curv*high**2+a*high>=b:
        for _ in range(24):
            mid=(l+u)/2
            if curv*mid**2+a*mid>=b:u=mid
            else:l=mid
    high=up(u);slope=up(slope)
    star=down(max(lo,min(high,slope/(2*k))))
    intercept=up((r*delta).hi); pos=up(max(F(0),(mu*delta).hi))
    hlow=down(h.lo);grad=slope-2*k*star
    tangent=k*star**2+max(0,grad)*high+min(0,grad)*lo
    J=up(max(F(0),(intercept+tangent)/hlow))
    if rlo<=6*J or D<=2*J or s.lo<=0:return "separation",None
    H=up((4*(pos+max(0,slope)*high)/hlow+2*J)/rlo)
    Jmin0=4*LOW*(1-xh)**2;Jmin1=min(I,I+psi(xh)-T)
    Jmin=min((1-u)*Jmin0+u*Jmin1 for u in (zl,zh))
    cost=down(max(il,LOW+Jmin-psi(xl)))
    rest=down(max(1-ALPHA/y.lo,(mu/s).lo))
    base=[rlo,up(r.hi),D,F(0),F(0),J,up(ih-j.lo),up(ALPHA*xh/2),down(xl*(1-xl)),up(xh*(1-xh)),
          up(y.hi),up(xh),up(min(peak-cost,xh*(1-xh)*lh)),F(0),H,up(max(0,peak-4*LOW))]
    other=[down(s.lo),up(s.hi),up(sigma.hi),Q,rest,down(ll),cost,LOW]
    record={"base":base,"other":other,"mom":[Q,lo,a,b,high,slope,star,intercept,pos,hlow]}
    for n in (1,4,12,32,64,96):
        if checks(record,n):return "energy",record|{"n":n}
    return "energy_miss",None

def pilot(stride):
    rows=list(remaining())
    histogram=Counter()
    sample=[]
    for e,box,event in rows[::stride]:
        code,proof=candidate(box)
        histogram[code]+=1
        sample.append({"event":e,"region":box,"source":event,"reason":code,"witness":proof})
    out=dict(archive=sha256(PACKAGE.read_bytes()).hexdigest(),stride=stride,histogram=histogram,rows=sample)
    (BASE/"build"/f"forest-direct-cor-pilot{stride}.json").write_text(json.dumps(out,default=str)+"\n",encoding="utf-8")
    print(histogram)
if __name__=="__main__":
    import sys
    sys.path.insert(0,str(BASE/"lean_suite"))
    from serial_slot import lean_slot
    with lean_slot():pilot(int(sys.argv[1]) if len(sys.argv)>1 else 128)
