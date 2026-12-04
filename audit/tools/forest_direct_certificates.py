"""Emit dyadic witnesses for the checked direct-moment and degree-cut rules."""
from fractions import Fraction as F
import json
from itertools import islice
from forest_supplemental_neighbours import remaining_boxes
from forest_direct_data import fields,LOW,ALPHA
from forest_neighbour_boxes import Span
from forest_guard_boxes import BASE,T
from forest_neighbour_tables import rational_lit

PREC=2**40
def down(x):return F((x*PREC).__floor__(),PREC)
def up(x):return -down(-x)

def checks(p,n):
    r,ru,D,_,_,J,A,dx,xy,XY,Y,X,cross,_,H,price=p["base"]
    sl,sh,sig,q,rest,L,cost,t=p["other"]
    for k in range(n):
        lo,hi=J*k/n,J*(k+1)/n
        m=min(1,max(0,1-2*L+2*max(0,sig)/sl))
        if q<rest:
            raw=sig-2*(1-q/rest)*lo
            tip=raw/(sl if raw>=0 else sh)
            if tip<2*L-1:continue
            m=min(m,max(0,1-2*L+2*max(0,tip)))
        purity=2*(r-2*hi-4*J)**2/(ru*(1-2*lo/D))
        bx=max(0,dx*J+min(0,2*A-dx)*lo)
        saving=purity-m*H
        bill=bx/r+Y*Y*J+cross/2-(xy*max(0,saving)+XY*min(0,saving))/4
        skew=min(1,Y*m+X*H,price/(4*t))
        if bill>=cost and bill+price*skew-2*t*skew**2>=2*t:return False
    return True

def witness(box):
    f=fields(box)
    if f is None:return
    r,q,h,s,p,sigma,slope,mu,j,xy,y,x,ceil,cost,ll,lh,ih=[f[k] for k in
        ('r','q','h','s','p','sigma','slope','mu','j','xy','y','x','ceiling','cost','ll','lh','ih')]
    if s.lo<=0:return
    quad=4+4*LOW; bend=4*LOW
    a=down(4*(r-q).lo-(s-8*Span(LOW,T)*p).hi)
    b=up((r*Span(sigma)).hi)
    D=up(ALPHA/(2*y.lo))
    lo=down(max(0,q.lo-r.hi)); Q=up(q.hi)
    hi=Q
    if Q<=D:hi=up(min(Q,q.hi*max(0,1-r.lo/D)))
    if hi<lo:return
    vertex=max(lo,min(hi,-a/(2*quad)))
    l,u=vertex,hi
    if quad*vertex**2+a*vertex>b:return
    if 2*quad*hi+a>=0 and quad*hi**2+a*hi>=b:
        for _ in range(24):
            mid=(l+u)/2
            if quad*mid**2+a*mid>=b:u=mid
            else:l=mid
    upper=up(u)
    slope=up(slope)
    star=down(max(lo,min(upper,slope/(2*bend))))
    intercept=up((r*f["delta"]).hi);pos=up(mu.hi*max(0,f["delta"].hi));hlo=down(h.lo)
    grad=slope-2*bend*star
    tangent=bend*star**2+max(0,grad)*upper+min(0,grad)*lo
    J=up(max(0,(intercept+tangent)/hlo))
    rlo=down(r.lo)
    if rlo<=6*J or D<=2*J:return
    H=up((4*(pos+max(0,slope)*upper)/hlo+2*J)/rlo)
    minimum=down(cost)
    rest=down(max(1-ALPHA/y.lo,mu.lo/s.hi))
    base=[rlo,up(r.hi),D,F(0),F(0),J,up(ih-j.lo),up(ALPHA*x.hi/2),down(xy.lo),up(xy.hi),
          up(y.hi),up(x.hi),up(min(ceil-minimum,xy.hi*lh)),F(0),H,up(max(0,ceil-4*LOW))]
    other=[down(s.lo),up(s.hi),up(sigma),Q,rest,down(ll),minimum,LOW]
    record={"base":base,"other":other,"mom":[Q,lo,a,b,upper,slope,star,intercept,pos,hlo]}
    for n in (1,4,12,32,64,96):
        if checks(record,n):
            record["n"]=n
            return record

def lean_row(name,box,proof):
    lit=lambda xs:", ".join(rational_lit(v) for v in xs)
    return f"def {name}Box : OuterRecord:=⟨{lit(v for pair in box for v in pair)}⟩\n"+\
           f"def {name}Panel : PanelParameters:=⟨⟨{lit(proof['base'])}⟩,{lit(proof['other'])}⟩\n"+\
           f"def {name}Mom : MomentWitness:=⟨{lit(proof['mom'])}⟩\n"+\
           f"theorem {name} : terminalCheck {name}Box {name}Panel {name}Mom {proof['n']}=true:=by decide +kernel\n"

def pilot():
    for event,label,box in remaining_boxes():
        if label!='momentos_directos':continue
        row=witness(box)
        if row:
            print(event,row["n"])
            module="Main_ForestDirectFirst"
            src="import Main_ForestDirectTerminal\nopen SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels\nnamespace SparseHalfSuite.DirectFirst\n"+lean_row("checked",box,row)+"end SparseHalfSuite.DirectFirst\n#print axioms SparseHalfSuite.DirectFirst.checked\n"
            (BASE/"lean_suite"/(module+".lean")).write_text(src,encoding="utf-8")
            (BASE/"build/direct-first.json").write_text(json.dumps({"event":event,"reason":label,"box":box,"witness":row},default=str,indent=2)+"\n",encoding="utf-8")
            break
    else:raise ValueError("No direct terminal passed")

if __name__=="__main__":
    pilot()
