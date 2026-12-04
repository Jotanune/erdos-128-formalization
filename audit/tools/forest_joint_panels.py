"""Construct rational Bernstein panels using the two actual archived moment rows."""
from fractions import Fraction as F
from functools import lru_cache
import argparse
import json
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

from forest_direct_data import ALPHA, LOW, T, fields
from forest_neighbour_boxes import Span
from forest_direct_certificates import checks, down, up
from forest_guard_boxes import BASE, I

PACKAGE=BASE/"main_paper/en/anc/forest.zip"

def joint_events():
    with ZipFile(PACKAGE) as archive:
        data=json.loads(archive.read("forest.json"))
    tail=((F(0),F(1)),(F(1,25),I),(F(0),F(1)))
    stack=[((F(1,3),F(3,8)),*tail),((F(3,8),F(23,50)),*tail)]
    for idx,event in enumerate(data["events"],1):
        region=stack.pop()
        if "split" in event:
            k=event["split"];a,b=region[k];mid=(a+b)/2
            stack.extend(region[:k]+(ab,)+region[k+1:] for ab in ((a,mid),(mid,b)))
        elif event["why"]=="momentos_conjuntos":
            yield idx,region,event
    assert not stack

def energy(data,J,H):
    r,q,s,mu,y,x,xy,ceil,cost,ll,lh,ih,j=[data[k] for k in
        ("r","q","s","mu","y","x","xy","ceiling","cost","ll","lh","ih","j")]
    if s.lo<=0 or 6*J>=r.lo:return
    D=up(ALPHA/(2*y.lo))
    if 2*J>=D:return
    minimum=down(cost)
    base=[down(r.lo),up(r.hi),D,F(0),F(0),J,up(ih-j.lo),up(ALPHA*x.hi/2),down(xy.lo),up(xy.hi),
          up(y.hi),up(x.hi),up(min(ceil-minimum,xy.hi*lh)),F(0),H,up(max(0,ceil-4*LOW))]
    other=[down(s.lo),up(s.hi),up(data["sigma"]),up(q.hi),down(max(1-ALPHA/y.lo,mu.lo/s.hi)),down(ll),minimum,LOW]
    record={"base":base,"other":other}
    for n in (1,4,12,32,64,96):
        if checks(record,n):
            return record|{"n":n}

@lru_cache(maxsize=4096)
def bernstein_weights(lo,hi,n):
    t=hi-lo
    if n==2:return ((1,lo,lo**2),(1,lo+t/2,lo**2+lo*t),(1,hi,hi**2))
    return ((1,lo,lo**2,lo**3),(1,lo+t/3,lo**2+2*lo*t/3,lo**3+lo**2*t),
            (1,lo+2*t/3,lo**2+4*lo*t/3+t*t/3,lo**3+2*lo**2*t+lo*t*t),(1,hi,hi**2,hi**3))

def upper(coeff,lo,hi):
    # All weights in this formula are nonnegative on a nonnegative degree cell.
    return max(sum(v.hi*w for v,w in zip(coeff,row)) for row in bernstein_weights(lo,hi,len(coeff)-1))

def candidate(region,event,depth):
    data=fields(region)
    if not data:return
    J,H=map(F,event["ceilings"])
    panel=energy(data,J,H)
    if not panel:return
    L=Span(*region[3]);q,r,p,h,y=[data[k] for k in ("q","r","p","h","y")]
    fixed=event.get("upper_price",False)
    cap=Span(region[2][1]) if fixed else Span(*region[2])
    τ=Span(LOW,T);k=4*τ
    s=(r/2-k*p*p)/q
    t=((τ-cap+(y*y)*(r/2))/(y*y))/q
    C=(h*L+r/2-t-k*p*p)/p
    α=ALPHA/y
    top=α.hi/2
    zero=Span(F(0))
    def row(coeff,obs):
        B,K,a,e,N=map(F,coeff)
        U=(J-r*(F(1,2)-L) if obs==0 else r*H)-B*(r*(s-r))-K*(r/2)
        def probe(lo,hi,piece):
            z,z1=(q,F(-1)) if piece=="low" else (zero,F(0)) if piece=="high" else (
                Span(max(0,q.lo-hi),max(0,q.hi-lo)),F(0))
            slopeZ=B*(s-2*k*p)+N*C
            curvature=(B+N)*k
            f0=-a*r-B*r*r-e*L+slopeZ*z-curvature*z*z+(-r*L if obs==0 else zero)-U
            fa=-B-curvature*z1*z1
            g=(C*z-k*z*z,h-t+C*z1-2*k*z*z1,-k*z1*z1)
            branches=[]
            for high in (False,True):
                sign=1 if high else -1
                lowW=max(F(1,2) if high else F(0),lo/h.hi)
                upW=min(F(1) if high else F(1,2),max(0,α.hi-lo)/h.lo)
                if lowW>upW:branches.append("vacant");continue
                fb=a+2*B*r-N*t+slopeZ*z1-2*curvature*z*z1+(L if obs==0 else -sign)-(K if high else 0)
                c,b=(e+r,N*h-1) if obs==0 else (Span(e),N*h+2*sign)
                aLo=min(c.lo+b.lo*lo,c.lo+b.lo*hi)
                aHi=max(c.hi+b.hi*lo,c.hi+b.hi*hi)
                options=[]
                if aLo>=0:
                    options.extend((("one",Span(1),zero),("capacity",α/h,-1/h)))
                    if not high:options.append(("lowerHalf",Span(F(1,2)),zero))
                elif aHi<=0:
                    options.append(("flip",zero,1/h))
                    if high:options.append(("upperHalf",Span(F(1,2)),zero))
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
        for lo,hi,piece in [(F(0),min(top,q.lo),"low"),(max(0,q.lo),min(top,q.hi),"crossing"),(max(0,q.hi),top,"high")]:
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
    return dict(region=region,coefficients=event["coefficients"],fixed=fixed,energy=panel,grids=grids)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--skip",type=int,default=0);parser.add_argument("--count",type=int,default=64)
    parser.add_argument("--limit",type=int,default=2);parser.add_argument("--depth",type=int,default=8)
    parser.add_argument("--unlinked",action="store_true")
    args=parser.parse_args()
    folder=BASE/"build/forest-joint-pilot"
    folder.mkdir(exist_ok=True)
    successes=0
    events=joint_events()
    if args.unlinked:
        from forest_direct_subdivision import residual
        missing={i for i,tag,_ in residual() if tag=="momentos_conjuntos"}
        events=(e for e in events if e[0] in missing)
    for pos,(idx,region,event) in enumerate(events):
        if pos<args.skip:continue
        if pos>=args.skip+args.count:break
        checked=candidate(region,event,args.depth)
        if checked:
            entry=dict(event=idx,archive_event_hash=sha256(json.dumps(event,sort_keys=True).encode()).hexdigest(),**checked)
            (folder/f"{idx}.json").write_text(json.dumps(entry,default=str)+"\n",encoding="utf-8")
            successes+=1
            print(idx,[len(x) for x in checked["grids"]],flush=True)
            if successes>=args.limit:break
    print("successful",successes,flush=True)
if __name__=="__main__":main()
