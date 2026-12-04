"""Identify larger rational boxes with the same marked-neighbourhood contradictions."""
from functools import lru_cache
from fractions import Fraction
import hashlib
import json
from forest_guard_boxes import BASE, read_boxes
from forest_guard_groups import grow
from forest_neighbour_boxes import field

def groups():
    src=BASE/"build/forest-neighbour-boxes.json"
    data=json.loads(src.read_bytes())
    match=lru_cache(maxsize=16384)(field)
    buckets={}
    for row in data["rows"]:
        box=tuple((Fraction(a),Fraction(b)) for a,b in row["box"])
        larger=grow(box,lambda value: match(tuple(value)))
        assert all(lo<=a<=b<=hi for (a,b),(lo,hi) in zip(box,larger))
        buckets.setdefault(larger,[]).append(row["event"])
    # The two original boxes whose full width is insufficient are covered by both closed halves of the z interval.
    missed=read_boxes({'varianza'},lambda b:(0,1) if not field(b) else None)['rows']
    assert [r['event'] for r in missed]==[198138,198139]
    halves={}
    for row in missed:
        box=tuple((Fraction(a),Fraction(b)) for a,b in row['box'])
        a,b=box[1];mid=(a+b)/2
        for interval in ((a,mid),(mid,b)):
            child=(box[0],interval,*box[2:])
            outer=grow(child,lambda val:match(tuple(val)))
            assert all(l<=v<=w<=h for (v,w),(l,h) in zip(child,outer)) and match(outer)
            buckets.setdefault(outer,[])
            halves.setdefault(outer,[]).append(dict(event=row['event'],interval=[str(q) for q in interval]))
    result=[]
    for box,ids in buckets.items():
        guard,gap=match(box)
        result.append(dict(box=[[str(a),str(b)] for a,b in box],guard=guard,gap=str(gap),events=ids,
                           subboxes=halves.get(box,[]),witness=(field(box,True) if guard==3 else None)))
    assert sum(len(v["events"]) for v in result)==len(data["rows"])==19197
    return dict(certificate_sha256=data["certificate_sha256"],geometry_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                leaf_count=len(data["rows"])+len(missed),split_leaves=missed,group_count=len(buckets),groups=result)

if __name__=="__main__":
    data=groups()
    (BASE/"build/forest-neighbour-groups.json").write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf-8")
    print(data["group_count"],data["leaf_count"])
