"""Certify a separating tangent for an empty interval of admissible hinge means."""
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
import sys
from forest_direct_correlated import ALPHA,BASE,F,I,LOW,T,checks,down,up,jets,psi
from forest_direct_cor_batches import DIR
sys.path.insert(0,str(BASE/"lean_suite"))
from serial_slot import lean_slot
OUT=BASE/"build/forest-direct-cor-empty"

def witness(region):
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=region
    if xl<F(3,8):return
    Box,make=jets()
    ranges=[Box(xl,xh),Box(zl,zh),Box(ll,lh)]
    C=make([(v.hi-v.lo)/2 for v in ranges])
    x,z,L=[C.variable(v,k) for k,v in enumerate(ranges)]
    τ=C(Box(LOW,T));y=1-x;y2=y**2;p=1/(2*y);q=1-p;h=x/y
    j=(1-z)*4*τ*y2+z*(I+x*(F(1,2)-x)/2-τ)
    mu=j/y2;r=2*mu;s=(j-τ)/(y2*q);sigma=(j*(1-2*q)-τ)/(y2*q)
    if s.lo<=0:return
    D=up(ALPHA/(2*y.lo))
    a=down((4*(r-q)-(s-8*τ*p)).lo);b=up((r*sigma).hi)
    Q=up(q.hi);lo=down(max(0,(q-r).lo));high=Q
    if Q<=D:high=min(Q,up(max(0,(q*(1-r/D)).hi)))
    k=4+4*LOW
    star=max(lo,min(high,-a/(2*k)))
    slope=2*k*star+a
    if b>= k*star**2+a*star+max(0,slope)*(lo-star)+min(0,slope)*(high-star):return
    peak=min(F(3197,20000),ih+xh*(1-xh)*lh)
    jlow=4*LOW*(1-xh)**2;jhigh=min(I,I+psi(xh)-T)
    cost=down(max(il,LOW+min((1-u)*jlow+u*jhigh for u in (zl,zh))-psi(xl)))
    rest=down(max(1-ALPHA/y.lo,(mu/s).lo))
    base=[down(r.lo),up(r.hi),D,F(0),F(0),F(0),up(ih-j.lo),up(ALPHA*xh/2),down(xl*(1-xl)),up(xh*(1-xh)),
          up(y.hi),up(xh),up(min(peak-cost,xh*(1-xh)*lh)),F(0),F(0),up(max(0,peak-4*LOW))]
    other=[down(s.lo),up(s.hi),up(sigma.hi),Q,rest,down(ll),cost,LOW]
    moment=[Q,lo,a,b,high,F(1),star,F(1),F(1),down(h.lo)]
    row=dict(base=base,other=other,mom=moment,n=1)
    if checks(row,1):return row

def run():
    OUT.mkdir(exist_ok=True)
    stats=Counter()
    for path in sorted(DIR.glob('*.json')):
        target=OUT/path.name
        source=sha256(path.read_bytes()).hexdigest()
        if target.is_file():
            assert json.loads(target.read_bytes())['block_sha256']==source
            continue
        data=json.loads(path.read_bytes())
        rows=[]
        missing=[g for g in data['groups'] if 'proof' not in g]
        if missing:
          with lean_slot():
            for g in missing:
                region=tuple(tuple(map(F,ab)) for ab in g['region'])
                record=witness(region)
                if record:rows.append(dict(events=g['events'],region=g['region'],proof=record))
                stats['inspected']+=len(g['events'])
        stats['saved']+=len(rows)
        target.write_text(json.dumps(dict(block_sha256=source,groups=rows),default=str,separators=(',',':'))+'\n',encoding='utf-8')
    print(stats)
if __name__=="__main__":run()
