"""Use the verified three-coordinate enclosures for the energy of an archived joint row."""
from fractions import Fraction as F
from forest_joint_panels import T,LOW,ALPHA,I,energy,fields
from forest_guard_boxes import psi
from forest_direct_certificates import down,up,checks
from forest_correlated_panels import jets

def strong(region,J,H):
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=region
    if xl<F(3,8):return None
    Box,make=jets()
    ranges=[Box(xl,xh),Box(zl,zh),Box(ll,lh)]
    C=make([(a.hi-a.lo)/2 for a in ranges])
    x,z,L=[C.variable(v,k) for k,v in enumerate(ranges)]
    τ=C(Box(LOW,T))
    y=1-x;y2=y**2;p=1/(2*y);q=1-p
    j=(1-z)*4*τ*y2+z*(I+x*(F(1,2)-x)/2-τ)
    mu=j/y2;r=2*mu;s=(j-τ)/(y2*q);sigma=(j*(1-2*q)-τ)/(y2*q)
    dmax=up(ALPHA/(2*y.lo))
    if down(r.lo)<=6*J or dmax<=2*J or down(s.lo)<=0:return None
    peak=min(F(3197,20000),ih+xh*(1-xh)*lh)
    j0=4*LOW*(1-xh)**2;j1=min(I,I+psi(xh)-LOW)
    bottom=min((1-u)*j0+u*j1 for u in (zl,zh))
    cost=down(max(il,LOW+bottom-psi(xl)))
    rest=down(max(1-ALPHA/y.lo,(mu/s).lo))
    base=[down(r.lo),up(r.hi),dmax,F(0),F(0),J,up(ih-j.lo),up(ALPHA*xh/2),down(xl*(1-xl)),up(xh*(1-xh)),
          up(y.hi),up(xh),up(min(peak-cost,xh*(1-xh)*lh)),F(0),H,up(max(0,peak-4*LOW))]
    other=[down(s.lo),up(s.hi),up(sigma.hi),up(q.hi),rest,down(ll),cost,LOW]
    panel=dict(base=base,other=other)
    for n in (1,4,12,32,64,96,192):
        if checks(panel,n):return panel|{"n":n}

def pilot():
    from collections import Counter
    import json
    from forest_joint_panels import BASE,joint_events
    from forest_joint_tighten import contract,viable
    decisions=json.loads((BASE/'build/math-drafts/joint-contraction-test.json').read_bytes())['sample']
    selected={e for e,why in decisions if why=='miss_energy'}
    stats=Counter();examples=[]
    for e,box,ev in joint_events():
        if e not in selected:continue
        J,H=map(F,ev["ceilings"])
        r=strong(box,J,H)
        if r: s='original';examples.append(e)
        else:
            c=contract(box)
            s='tight' if viable(c) and strong(c,J,H) else 'miss'
        stats[s]+=1
    print(dict(stats),'examples',examples[:8])

if __name__=="__main__":
    from forest_efficiency_worker import bind
    bind(14)
    pilot()
