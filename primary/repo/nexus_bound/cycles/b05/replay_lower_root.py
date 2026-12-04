"""Replay only the small lower-root subtree of the accepted certificate."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import monotonic


BASE=Path("../.aporithm/research/COTA_GLOBAL_0249").resolve()
SOURCE=BASE/"cobertura_momentos_02450.json"
SOURCE_SHA="abec25edf3581f4887f3098cde36fd16aee854d9eb3c649bb99bd7d935f1d15f"
sys.path.insert(0,str(BASE))
import verificar_momentos_conjuntos as archived


def lower_events(events):
    remaining=1
    for index,event in enumerate(events):
        remaining+=1 if "split" in event else -1
        if not remaining:
            return events[index+1:],index+1
    raise ValueError("No complete first subtree")


def pure_shrink(T,x,z):
    k=4*T
    cap=T/(x.lo*(1-x.lo))
    candidates=(F(0),F(1,100),F(1,50),F(3,100),F(1,25))
    for eta in candidates:
        slope=1+(2*k+2*cap+eta)/(1+k)-8*cap-2*eta
        test=cap-k+(2*k+2*cap+eta)**2/(4*(1+k))-(2*cap+eta)*2*cap
        if slope<=0 or test>=0:
            continue
        eps=eta**2/(32*T)+F(1,10**7) if eta else F(0)
        if eta:
            assert 0<eps<eta and (eta-eps)**2/4<8*T*eps
        y,d=1-x.hi,F(1,2)-x.hi
        bound=4*T*d-eps*y
        if bound<=0:
            return z
        # N(x)= (1-x)(1/2-x) [4T(1/2-x)-epsilon(1-x)]
        # is decreasing on this interval. At any feasible point x*j
        # exceeds T*(1-x)-epsilon*(1-x)^2*(1/2-x).
        width=max(F(2,47)+archived.old.psi(v,True)-T-4*T*(1-v)**2
                  for v in (x.lo,x.hi))
        if width<=0:
            return None
        lower=y*d*bound/(x.hi*width)
        return archived.Box(max(z.lo,lower),z.hi) if lower<=z.hi else None
    return z


def checked_leaf(T,event,box):
    if box[2][1]<=F(411,10000):
        return "B3_low_cut"
    x,z,i,L=[archived.Box(*b) for b in box]
    i=archived.Box(max(i.lo,F(411,10000)),i.hi)
    z=pure_shrink(T,x,z)
    if z is None:
        return "shifted_pure_degree"
    try:
        reason=archived.old.sign(x,z,T,True,i.hi,i.lo,L.lo,L.hi)
        if reason:
            return "original:"+reason
    except (AssertionError,ZeroDivisionError,ValueError):
        pass
    try:
        data=archived.price_data(T,x,z,i,L,event.get("upper_price",False),event.get("centered",False))
        if archived.direct_test(data):
            return "direct"
        if event["why"]=="momentos_conjuntos":
            ceilings=list(map(F,event["ceilings"]))
            centered=event.get("centered",False)
            verify=archived.centered_prove if centered else archived.prove
            kwargs={"fast":event.get("fast",False)} if centered else {}
            if all(verify(data,list(map(F,row)),kind,ceil,15,**kwargs)[0]
                   for row,kind,ceil in zip(event["coefficients"],("J","B"),ceilings,strict=True)):
                if archived.physical_test(data,*ceilings,96):
                    return "moment_dual"
    except (AssertionError,ZeroDivisionError,ValueError):
        pass
    if L.lo==0 and L.hi==1:
        try:
            if archived.refinement.interior(x,z,T,True,i.lo,i.hi,1):
                return "one_cost_split"
        except (AssertionError,ZeroDivisionError,ValueError):
            pass
    return None


def small_repair(T,event,box,depth):
    reason=checked_leaf(T,event,box)
    if reason or depth==0:
        return reason
    scales=(F(24),F(1),F(20),F(1,8))
    axis=max(range(4),key=lambda k:(box[k][1]-box[k][0])*scales[k])
    children=archived.children(box,0,axis)
    if all(small_repair(T,event,child,depth-1) for child,_ in children):
        return "bounded_repair"
    return None


def verify(target):
    if target<F(489,20000):
        raise ValueError("The B3 cut guard requires at least 489/20000.")
    archived.old.guards(target)
    start=monotonic()
    raw=SOURCE.read_bytes()
    assert sha256(raw).hexdigest()==SOURCE_SHA
    events=json.loads(raw)["events"]
    lower, skipped=lower_events(events)
    remaining=[archived.initial_boxes()[0]]
    counts=Counter()
    first=[]
    for n,event in enumerate(lower,1):
        if monotonic()-start>17:
            return {"status":"local_budget_limit","processed":n-1,"counts":counts,
                    "first_open":first,"seconds":monotonic()-start}
        assert remaining
        box,depth=remaining.pop()
        if "split" in event:
            assert len(event)==1 and depth<66
            remaining.extend(archived.children(box,depth,event["split"]))
            continue
        reason=small_repair(target,event,box,4)
        counts[reason or "open"]+=1
        if not reason and len(first)<8:
            first.append({"event":skipped+n,"why":event["why"],
                          "box":[list(map(str,axis)) for axis in box]})
    assert not remaining
    return {"status":"covered" if not counts["open"] else "incomplete",
            "target":str(target),"volume_scope":"lower root only, x in [1/3,3/8]",
            "ignored_upper_events":skipped,"lower_events":len(lower),"counts":counts,
            "first_open":first,"historical_sha256":SOURCE_SHA,"seconds":monotonic()-start}


if __name__=="__main__":
    print(json.dumps(verify(F(sys.argv[1])),indent=2))
