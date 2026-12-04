"""Identify the original geometric leaves closed by the outer physical inequalities."""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import zipfile

BASE = Path(__file__).resolve().parents[1]
I = F(2, 47)
T = F(49, 2000)
RHO = F(3197, 10000)
TILT = F(1, 42)
CATEGORIES = {"energia_del_lado", "coste_del_corte", "densidad_del_cruce"}

def psi(x):
    return 3*x*x/2-5*x/4+F(9,32) if x<=F(3,8) else x*(F(1,2)-x)/2

def inspect_box(box):
    (xl,xh),(zl,zh),(il,ih),(ll,lh) = box
    lo = 4*T*(1-xh)**2
    hi = min(I,I+psi(xl)-T)
    other = min(I,I+psi(xh)-T)
    low_j = min((1-z)*lo+z*other for z in (zl,zh))
    cost = max(il,T+low_j-psi(xl))
    price = RHO/2
    tilt = F(1,25)/(1-TILT)**2 < cost
    if tilt:
        price = (RHO-TILT*TILT/2)/(2*(1-TILT*TILT))
    gap = (lo-hi,cost-ih,cost+xl*(1-xl)*ll-price)
    return next(((i,x) for i,x in enumerate(gap) if x>0),None)

def pure_box(box):
    (xl,xh),(zl,zh),_,_=box
    a,b=1-xh,1-xl
    lower0,upper0=4*T*a*a,4*T*b*b
    lower1=min(I,I+psi(xh)-T)
    upper1=min(I,I+psi(xl)-T)
    low=max(4*T,min((1-z)*lower0+z*lower1 for z in (zl,zh))/(b*b))
    high=max((1-z)*upper0+z*upper1 for z in (zl,zh))/(a*a)
    gap0=(2*low)**2-(high-4*T+(4*T+high)**2/(1+4*T))
    gap1=T-xh*(1-xh)*high
    return (3,min(gap0,gap1)) if min(gap0,gap1)>0 else None

def read_boxes(categories=CATEGORIES, inspect=inspect_box):
    package = BASE/"main_paper/en/anc/forest.zip"
    with zipfile.ZipFile(package) as archive:
        raw = archive.read("forest.json")
    data = json.loads(raw)
    assert data["umbral"] == "49/2000" and not data["pending"] and data["open"] is None
    tail = ((F(0),F(1)),(F(1,25),I),(F(0),F(1)))
    stack = [(((F(1,3),F(3,8)),*tail),0),(((F(3,8),F(23,50)),*tail),0)]
    rows = []
    counts = Counter()
    accepted = Counter()
    for event_no,event in enumerate(data["events"],1):
        box,depth = stack.pop()
        if "split" in event:
            axis = event["split"]
            assert type(axis) is int and 0<=axis<4 and depth<66
            lo,hi = box[axis]
            mid = (lo+hi)/2
            for cut in ((lo,mid),(mid,hi)):
                stack.append((box[:axis]+(cut,)+box[axis+1:],depth+1))
            continue
        reason=event["why"]
        counts[reason]+=1
        if reason in categories:
            result = inspect(box)
            if result:
                guard,gap=result
                accepted[reason]+=1
                rows.append(dict(event=event_no,reason=reason,guard=guard,gap=str(gap),
                                 box=[[str(lo),str(hi)] for lo,hi in box]))
    assert not stack and sum(counts.values())==99075
    return dict(certificate_sha256=hashlib.sha256(raw).hexdigest(),leaf_types=dict(counts),
                input_counts={r:counts[r] for r in sorted(categories)},accepted=dict(accepted),rows=rows)

if __name__=="__main__":
    import sys
    pure=sys.argv[1:]==["--pure"]
    data=read_boxes({"momento_puro"},pure_box) if pure else read_boxes()
    name="forest-pure-boxes.json" if pure else "forest-guard-boxes.json"
    (BASE/"build"/name).write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf-8")
    print(data["input_counts"],data["accepted"])
