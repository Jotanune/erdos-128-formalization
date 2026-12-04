"""Replay a deterministic sample of the unlinked forest using the signed neighbourhood tests."""
from collections import Counter
from fractions import Fraction as F
import json
from zipfile import ZipFile
from forest_inherited_geometry import BASE, inventory
from forest_neighbour_boxes import field
from forest_guard_boxes import T,I

def remaining_boxes():
    linked=inventory()[2]
    linked.update(row["event"] for row in json.loads((BASE/"build/forest-inherited-geometry.json").read_bytes())["witnesses"])
    linked.update(k for row in json.loads((BASE/"build/forest-extra-pure.json").read_bytes())["groups"] for k in row["events"])
    assert len(linked)==30692
    with ZipFile(BASE/"main_paper/en/anc/forest.zip") as source:
        events=json.loads(source.read("forest.json"))["events"]
    tail=((F(0),F(1)),(F(1,25),I),(F(0),F(1)))
    stack=[((F(1,3),F(3,8)),*tail),((F(3,8),F(23,50)),*tail)]
    for n,event in enumerate(events,1):
        box=stack.pop()
        if "split" in event:
            k=event["split"];a,b=box[k];m=(a+b)/2
            stack.extend(box[:k]+(ab,)+box[k+1:] for ab in ((a,m),(m,b)))
        elif n not in linked:
            yield n,event["why"],box
    assert not stack

def pilot():
    counts=Counter()
    for pos,(event,why,box) in enumerate(remaining_boxes()):
        if pos%128:continue
        row=field(box,budget=True,threshold_band=(T-F(1,2**40),T))
        counts[row[0] if row else None]+=1
    print(counts)

if __name__=="__main__":
    pilot()
