"""Try direct moment inequalities on small subdivisions of unreconciled original cells."""
from collections import Counter
import json
from itertools import product
from functools import lru_cache
from forest_direct_batches import BASE,DIRECTORY
from forest_supplemental_neighbours import remaining_boxes
from forest_direct_certificates import witness

def residual():
    seen={e for p in DIRECTORY.glob('*.json') for g in json.loads(p.read_bytes())['groups'] for e in g['events']}
    assert len(seen)==18897
    return (r for r in remaining_boxes() if r[0] not in seen)

@lru_cache(maxsize=256)
def test(box):
    return witness(box)

def cuts(box,axis):
    a,b=box[axis];m=(a+b)/2
    return tuple(box[:axis]+(interval,)+box[axis+1:] for interval in ((a,m),(m,b)))

def bounded(box,depth,axes):
    proof=test(box)
    if proof:return {"leaf":proof}
    if not depth:return
    for axis in axes:
        left,right=cuts(box,axis)
        # Compare the more expensive upper price before recursively searching its sibling.
        r=bounded(right,depth-1,axes)
        if r:
            l=bounded(left,depth-1,axes)
            if l:return {"axis":axis,"left":l,"right":r}

def pilot():
    counts=Counter()
    for pos,(event,tag,box) in enumerate(r for r in residual() if r[1]=='momentos_directos'):
        if pos%256:continue
        point=tuple((a,a) for a,b in box)
        if test(point):counts["lower corner"]+=1
        strict=bounded(box,2,(0,1,3,2))
        counts["two bisections" if strict else "open"]+=1
    print(dict(counts),flush=True)

if __name__=="__main__":pilot()
