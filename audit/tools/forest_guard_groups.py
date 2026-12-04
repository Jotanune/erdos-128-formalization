"""Coarsen the recorded outer exclusions while keeping a checked enclosure of every leaf."""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
from forest_guard_boxes import BASE, I, inspect_box, pure_box

ROOTS=(((F(1,3),F(3,8)),(F(0),F(1)),(F(1,25),I),(F(0),F(1))),
       ((F(3,8),F(23,50)),(F(0),F(1)),(F(1,25),I),(F(0),F(1))))

def grow(box, test=inspect_box):
    root=ROOTS[int(box[0][0]>=F(3,8))]
    expanded=list(box)
    for axis in (3,1,2,0):
        original=expanded[axis]
        expanded[axis]=root[axis]
        if test(expanded):
            continue
        expanded[axis]=original
        while expanded[axis]!=root[axis]:
            lo,hi=expanded[axis]
            width=hi-lo
            step=(lo-root[axis][0])/width
            assert step.denominator==1
            widened=(lo-width,hi) if int(step)%2 else (lo,hi+width)
            expanded[axis]=widened
            if not test(expanded):
                expanded[axis]=(lo,hi)
                break
        lo,hi=expanded[axis]
        if axis in (2,3):
            expanded[axis]=(lo,root[axis][1])
            if not test(expanded):
                expanded[axis]=(lo,hi)
    return tuple(expanded)

def grouped(pure=False):
    source=BASE/"build"/("forest-pure-boxes.json" if pure else "forest-guard-boxes.json")
    test=pure_box if pure else inspect_box
    data=json.loads(source.read_text(encoding="utf-8"))
    groups={}
    for row in data["rows"]:
        box=tuple((F(a),F(b)) for a,b in row["box"])
        larger=grow(box,test)
        assert all(lo<=a<=b<=hi for (a,b),(lo,hi) in zip(box,larger))
        assert test(larger)
        groups.setdefault(larger,[]).append(row["event"])
    result=[]
    for box,ids in groups.items():
        guard,gap=test(box)
        result.append(dict(box=[[str(a),str(b)] for a,b in box],guard=guard,gap=str(gap),events=ids))
    assert sum(len(g["events"]) for g in result)==len(data["rows"])==(925 if pure else 9044)
    return dict(certificate_sha256=data["certificate_sha256"],geometry_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                leaf_count=len(data["rows"]),group_count=len(result),groups=result)

if __name__=="__main__":
    import sys
    pure=sys.argv[1:]==["--pure"]
    data=grouped(pure)
    name="forest-pure-groups.json" if pure else "forest-guard-groups.json"
    (BASE/"build"/name).write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf-8")
    print(data["group_count"],data["leaf_count"])
