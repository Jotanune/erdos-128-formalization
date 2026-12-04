"""Recognize pure-moment terminals across the other archived leaf labels."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from zipfile import ZipFile
from forest_inherited_geometry import BASE, inventory
from forest_guard_boxes import I,T,psi

BOTTOM=T-F(1,2**40)
@lru_cache(maxsize=None)
def closes(x,z):
    xl,xh=x;zl,zh=z
    a,b=1-xh,1-xl
    lo0,hi0=4*BOTTOM*a*a,4*T*b*b
    lo1,hi1=min(I,I+psi(xh)-T),min(I,I+psi(xl)-BOTTOM)
    mix=lambda q,r,s:(1-q)*r+q*s
    low=max(4*BOTTOM,min(mix(q,lo0,lo1) for q in z)/(b*b))
    high=max(mix(q,hi0,hi1) for q in z)/(a*a)
    return (0<=BOTTOM and F(1,3)<=xl<=xh<=F(1,2) and 0<=zl<=zh<=1 and min(I,I+psi(xl)-T)>=0
            and high-4*BOTTOM+(4*T+high)**2/(1+4*BOTTOM)<(2*low)**2 and xh*(1-xh)*high<BOTTOM)

@lru_cache(maxsize=None)
def proof(x,z,depth=4):
    if closes(x,z):return ".leaf"
    if depth==0 or any(not closes((a,a),(b,b)) for a in x for b in z):return None
    for axis in (0,1):
        a,b=(x,z)[axis]
        if a==b:continue
        middle=(a+b)/2
        pieces=((a,middle),(middle,b))
        child=[proof(part,z,depth-1) if axis==0 else proof(x,part,depth-1) for part in pieces]
        if all(child):
            return "("+(".shore" if axis==0 else ".energy")+" "+child[0]+" "+child[1]+")"
    return None

def data():
    archived=inventory()[2]
    inherited=json.loads((BASE/"build/forest-inherited-geometry.json").read_bytes())["witnesses"]
    archived.update(row["event"] for row in inherited)
    assert len(archived)==29192
    with ZipFile(BASE/"main_paper/en/anc/forest.zip") as source:raw=source.read("forest.json")
    events=json.loads(raw)["events"]
    tail=((F(0),F(1)),(F(1,25),I),(F(0),F(1)))
    stack=[((F(1,3),F(3,8)),*tail),((F(3,8),F(23,50)),*tail)]
    groups={}
    leaves=0
    oldlabels=Counter()
    for number,event in enumerate(events,1):
        box=stack.pop()
        if "split" in event:
            axis=event["split"];a,b=box[axis];m=(a+b)/2
            stack.extend(box[:axis]+(interval,)+box[axis+1:] for interval in ((a,m),(m,b)))
            continue
        leaves+=1
        if number in archived or not proof(box[0],box[1]):continue
        assert F(1,25)<=box[2][0]<=box[2][1]<=I and 0<=box[3][0]<=box[3][1]<=1
        groups.setdefault(box[:2],[]).append(number)
        oldlabels[event["why"]]+=1
    assert not stack and leaves==99075
    return {"forest_sha256":sha256(raw).hexdigest(),"previously_linked":len(archived),
            "old_labels":dict(sorted(oldlabels.items())),"additional":sum(oldlabels.values()),
            "groups":[{"xz":[list(map(str,k)) for k in key],"tree":proof(*key),"events":values} for key,values in groups.items()]}

if __name__=="__main__":
    d=data()
    (BASE/"build/forest-extra-pure.json").write_text(json.dumps(d,separators=(",",":"))+"\n",encoding="utf-8")
    print(d["additional"],len(d["groups"]),d["old_labels"])
