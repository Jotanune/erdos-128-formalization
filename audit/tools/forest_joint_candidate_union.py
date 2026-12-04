"""Index candidate rows against the actual archived events and both covering grids."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from forest_direct_subdivision import cuts, residual
from forest_joint_panels import ALPHA, BASE, LOW, PACKAGE, T, joint_events

STREAMS = ("forest-joint-blocks","forest-correlated-blocks","forest-joint-correlated",
           "forest-shared-blocks","forest-joint-rescued")
OUT = BASE/"build/forest-joint-candidate-union.json"

def rectangle(data):
    return tuple(tuple(map(F, ab)) for ab in data)

def inspect_row(box, event, row):
    assert rectangle(row["region"]) == box
    assert row["coefficients"] == event["coefficients"]
    assert row["fixed"] is event.get("upper_price",False)
    energy=row["energy"]
    assert [F(energy["base"][i]) for i in (5,14)] == list(map(F,event["ceilings"]))
    assert F(energy["other"][-1]) == LOW and type(energy["n"]) is int and energy["n"]>0
    assert len(row["grids"])==2
    top=ALPHA/(2*(1-box[0][1]))
    qlo=1-1/(2*(1-box[0][1]))
    qhi=1-1/(2*(1-box[0][0]))
    intervals=0
    for grid in row["grids"]:
        lo=F(0)
        for end,p,a,b in grid:
            hi=F(end)
            assert lo < hi and p in ("low","crossing","high")
            if p=="low":assert hi<=qlo
            if p=="high":assert qhi<=lo
            for side in (a,b):
                if isinstance(side,list):
                    assert len(side)==4 and side[0]=="mixed"
                    _,lower,upper,peak=side
                    assert F(lower)<=F(upper)
                    F(peak)
                else: assert side in ("vacant","one","capacity","lowerHalf","tail","upperHalf","flip")
            lo=hi
            intervals+=1
        assert lo==top
    return (1,intervals,energy["n"])

def inspect_tree(box, event, node):
    if set(node)=={"leaf"}:
        return inspect_row(box,event,node["leaf"])
    assert set(node)=={"axis","left","right"} and node["axis"] in (0,1,3)
    left,right=cuts(box,node["axis"])
    l=inspect_tree(left,event,node["left"])
    r=inspect_tree(right,event,node["right"])
    return tuple(a+b for a,b in zip(l,r,strict=True))

def run():
    target={e for e,tag,_ in residual() if tag=="momentos_conjuntos"}
    assert len(target)==20076
    original={e:(b,event) for e,b,event in joint_events() if e in target}
    assert set(original)==target
    register={}
    sources={}
    by_family=Counter()
    for stream in STREAMS:
        for path in sorted((BASE/"build"/stream).glob("*.json")):
            raw=path.read_bytes()
            data=json.loads(raw)
            rows=data.get("rows",[data]); rel=path.relative_to(BASE).as_posix()
            for index,row in enumerate(rows):
                e=row["event"]
                assert e in original
                if e in register:continue
                box,event=original[e]
                event_hash=sha256(json.dumps(event,sort_keys=True).encode()).hexdigest()
                assert row["archive_event_hash"]==event_hash
                if "tree" in row:
                    assert rectangle(row["box"])==box
                    count=inspect_tree(box,event,row["tree"])
                else:count=inspect_row(box,event,row)
                register[e]=[rel,index,event_hash,*count]
                by_family[stream]+=1
                if rel not in sources:sources[rel]=sha256(raw).hexdigest()
    result=dict(interpretation="Certificate choices and exact box, price, ceiling, and grid concordance. A Lean row receipt and its physical theorem are required separately.",
        archive=sha256(PACKAGE.read_bytes()).hexdigest(),band=[str(LOW),str(T)],target=len(target),represented=len(register),
        missing=sorted(target-set(register)),families=by_family,sources=sources,
        subboxes=sum(r[3] for r in register.values()),degree_intervals=sum(r[4] for r in register.values()),
        energy_intervals=sum(r[5] for r in register.values()),events=dict(sorted(register.items())))
    temp=OUT.with_suffix(".tmp")
    temp.write_bytes((json.dumps(result,separators=(",",":"))+"\n").encode());temp.replace(OUT)
    print({k:v for k,v in result.items() if k not in ("sources","events","missing")},flush=True)
if __name__=="__main__":
    from forest_efficiency_worker import bind
    bind(14)
    run()
