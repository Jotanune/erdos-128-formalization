"""Rational candidate generation in the original x,z,L coordinates; no optimizer."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import comb
from zipfile import ZipFile
import argparse
import ast
import json
from forest_joint_panels import BASE, PACKAGE, joint_events, fields, energy, LOW, T, ALPHA, down, up, bernstein_weights
from forest_guard_boxes import I

@lru_cache(maxsize=1)
def jets():
    """Only import the three exact arithmetic definitions from the pinned supplement."""
    with ZipFile(PACKAGE) as z:
        def install(member, names, env):
            tree=ast.parse(z.read(member).decode("utf-8").replace(chr(13),""))
            tree.body=[node for node in tree.body if isinstance(node,(ast.ClassDef,ast.FunctionDef)) and node.name in names]
            assert {node.name for node in tree.body}==set(names)
            exec(compile(tree,member,"exec"),env)
        env={"F":F,"comb":comb}
        install("CERTIFICADO_024889/momentos_de_precio_y_cuota.py",["Interval","interval"],env)
        env["Box"]=env["Interval"]
        install("intervalos_centrados.py",["power","centered_interval_type"],env)
        return env["Box"],env["centered_interval_type"]

def polynomial_upper(coeff,lo,hi,radii):
    result=[]
    for weights in bernstein_weights(lo,hi,len(coeff)-1):
        raw=sum(w*c.hi for w,c in zip(weights,coeff))
        center=sum(w*c.center.hi for w,c in zip(weights,coeff))
        dev=0
        for axis,radius in enumerate(radii):
            left=sum(w*c.gradient[axis].lo for w,c in zip(weights,coeff))
            right=sum(w*c.gradient[axis].hi for w,c in zip(weights,coeff))
            dev+=radius*max(abs(left),abs(right))
        result.append(min(raw,center+dev))
    return max(result)

def candidate(region,event,depth,axes):
    if region[0][0]<F(3,8):return
    data=fields(region)
    if not data:return
    J,H=map(F,event["ceilings"])
    panel=energy(data,J,H)
    if not panel:return
    box,make=jets()
    ranges=(*[box(*region[k]) for k in (0,1,3)],box(LOW,T),box(*region[2]))
    radii=[(ranges[k].hi-ranges[k].lo)/2 for k in axes]
    cls=make(radii)
    def constant(a,b=None):return cls(box(a,b))
    def coord(k):return cls.variable(ranges[k],axes.index(k)) if k in axes else cls(ranges[k])
    def upper(coeff,lo,hi):return polynomial_upper(coeff,lo,hi,radii)
    x,z,L,τ,cost=map(coord,range(5))
    y=1-x
    p=1/(2*y)
    q=1-p
    h=x/y
    j=(1-z)*4*τ*y**2+z*(I+x*(F(1,2)-x)/2-τ)
    r=2*(j/y**2)
    fixed=event.get("upper_price",False)
    cap=constant(region[2][1]) if fixed else cost
    k=4*τ
    s=(r/2-k*(p*p))/q
    t=((τ-cap+(y*y)*(r/2))/(y*y))/q
    C=(h*L+r/2-t-k*(p*p))/p
    α=ALPHA/y
    qbox,hbox=data["q"],data["h"]
    alpha_top=ALPHA/data["y"].lo
    top=alpha_top/2
    zero=constant(0)
    def row(coeff,obs):
        B,K,a,e,N=map(F,coeff)
        U=(J-r*(F(1,2)-L) if obs==0 else r*H)-B*(r*(s-r))-K*(r/2)
        def probe(lo,hi,piece):
            z,z1=(q,F(-1)) if piece=="low" else (zero,F(0)) if piece=="high" else (
                constant(max(0,qbox.lo-hi),max(0,qbox.hi-lo)),F(0))
            slopeZ=B*(s-2*k*p)+N*C
            curvature=(B+N)*k
            f0=-a*r-B*(r*r)-e*L+slopeZ*z-curvature*(z*z)+(-r*L if obs==0 else zero)-U
            fa=-B-curvature*(z1*z1)
            g=(C*z-k*(z*z),h-t+C*z1-2*k*z*z1,-k*(z1*z1))
            branches=[]
            for high in (False,True):
                sign=1 if high else -1
                lowW=max(F(1,2) if high else F(0),lo/hbox.hi)
                upW=min(F(1) if high else F(1,2),max(0,alpha_top-lo)/hbox.lo)
                if lowW>upW:branches.append("vacant");continue
                fb=a+2*B*r-N*t+slopeZ*z1-2*curvature*z*z1+(L if obs==0 else -sign)-(K if high else 0)
                c,b=(e+r,N*h-1) if obs==0 else (constant(e),N*h+2*sign)
                aLo=min(c.lo+b.lo*lo,c.lo+b.lo*hi)
                aHi=max(c.hi+b.hi*lo,c.hi+b.hi*hi)
                options=[]
                if aLo>=0:
                    options.extend((("one",constant(1),zero),("capacity",α/h,-1/h)))
                    if not high:options.append(("lowerHalf",constant(F(1,2)),zero))
                elif aHi<=0:
                    options.append(("flip",zero,1/h))
                    if high:options.append(("upperHalf",constant(F(1,2)),zero))
                for name,ec,eb in options:
                    if upper((f0+c*ec,fb+c*eb+b*ec,fa+b*eb),lo,hi)<=0:
                        branches.append(name);break
                else:
                    if aLo>=0 and lo>0 and upper((c*g[0],h*f0+b*g[0]+c*g[1],
                        h*fb+b*g[1]+c*g[2],h*fa+b*g[2]),lo,hi)<=0:
                        branches.append("tail");continue
                    aLo,aHi,fc=down(aLo),up(aHi),up(upper((f0,fb,fa),lo,hi))
                    if fc+max(aLo*lowW,aLo*upW,aHi*lowW,aHi*upW)<=0:
                        branches.append(["mixed",aLo,aHi,fc]);continue
                    return
            return [hi,piece,*branches]
        def subdivide(lo,hi,piece,remaining):
            result=probe(lo,hi,piece)
            if result:return [result]
            if remaining:
                mid=(lo+hi)/2
                left=subdivide(lo,mid,piece,remaining-1)
                if left:
                    right=subdivide(mid,hi,piece,remaining-1)
                    if right:return left+right
        result=[]
        for lo,hi,piece in [(F(0),min(top,qbox.lo),"low"),(max(0,qbox.lo),min(top,qbox.hi),"crossing"),(max(0,qbox.hi),top,"high")]:
            if lo>=hi:continue
            local=subdivide(lo,hi,piece,depth)
            if not local:return
            result+=local
        return result
    grids=[]
    for obs,coeff in enumerate(event["coefficients"]):
        table=row(coeff,obs)
        if not table:return
        grids.append(table)
    return dict(region=region,coefficients=event["coefficients"],fixed=fixed,energy=panel,grids=grids,axes=axes)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--skip",type=int,default=0);p.add_argument("--count",type=int,default=5)
    p.add_argument("--axes",default="0,1,2");p.add_argument("--depth",type=int,default=7)
    a=p.parse_args()
    axes=[int(v) for v in a.axes.split(",") if v]
    full=json.loads((BASE/"build/forest-joint-scan.json").read_bytes())
    passed=set(full["passed_events"])
    wanted={eid for path in (BASE/"build/forest-joint-blocks").glob("*.json")
            for eid in json.loads(path.read_bytes())["inspected"]}-passed
    todo=(r for r in joint_events() if r[0] in wanted and r[2].get("centered"))
    from itertools import islice
    from time import monotonic
    start=monotonic()
    folder=BASE/"build/forest-joint-correlated";folder.mkdir(exist_ok=True)
    for eid,region,event in islice(todo,a.skip,a.skip+a.count):
        data=candidate(region,event,a.depth,axes)
        print(eid,"pass" if data else "inconclusive",round(monotonic()-start,2),flush=True)
        if data:
            data.update(event=eid,archive_event_hash=sha256(json.dumps(event,sort_keys=True).encode()).hexdigest())
            (folder/f"{eid}.json").write_text(json.dumps(data,default=str)+"\n",encoding="utf-8")
            break
