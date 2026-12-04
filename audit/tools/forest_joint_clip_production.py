"""Test the cheaper physical purchase on the joint family's original boxes."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from forest_direct_cor_trees import terminal, cheap, cuts
from forest_joint_panels import BASE, PACKAGE, joint_events, F
from forest_efficiency_worker import bind

FOLDER = BASE/"build/forest-joint-clipped"
BASELINE = BASE/"build/forest-priority-baseline.json"
BLOCK = 32
def sectors():
    raw = BASELINE.read_bytes()
    assert sha256(raw).hexdigest()=="890258b815a451c47b5397ad8b3c1ea1fc9c557cb3babee5e5f60e988b6bba4a"
    data = json.loads(raw)
    ids = {e for g in data["classes"] if g["mechanism"]=="momentos_conjuntos" for e in g["events"]}
    assert len(ids)==20068
    return [(e,b) for e,b,_ in joint_events() if e in ids]

def refine(box,depth,budget):
    b = cheap(box)
    if b is None: return ["v"]
    local = terminal(b)
    if local is not None: return [local]
    if depth==0 or budget[0]==0: return None
    if depth>=9:
        # A failed point only stops this cheap search. It never certifies a cell.
        for u,v in ((1,1),(0,0),(1,0),(0,1)):
            xyz = (b[0][u],b[1][v],b[2][1],b[3][v])
            point = tuple((x,x) for x in xyz)
            physical = cheap(point)
            if physical is not None and terminal(physical) is None: return None
    budget[0]-=1
    k=max(range(4),key=lambda j:(b[j][1]-b[j][0])*(8,F(1,2),35,1)[j])
    left,right=cuts(b,k)
    u=refine(right,depth-1,budget)
    if u:
        l=refine(left,depth-1,budget)
        if l:return l+u+["s"+str(k)]
    return None

def run(first,last,seconds):
    rows=sectors()
    FOLDER.mkdir(exist_ok=True)
    inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in (PACKAGE,BASELINE,Path(__file__),Path(__file__).with_name("forest_direct_cor_trees.py"))}
    start=time.monotonic()
    for b in range(first,min(last,(len(rows)+BLOCK-1)//BLOCK)):
        if time.monotonic()-start>=seconds:break
        path=FOLDER/f"{b:04}.json"
        section=rows[b*BLOCK:(b+1)*BLOCK]
        ids=[e for e,_ in section]
        if path.exists():
            d=json.loads(path.read_bytes());assert d["events"]==ids and d["inputs"]==inputs
            continue
        found=[]
        for e,box in section:
            tokens=refine(box,11,[160])
            if tokens:found.append(dict(events=[e],box=box,tokens=tokens))
        d=dict(events=ids,groups=found,inputs=inputs)
        tmp=path.with_suffix(".tmp")
        tmp.write_bytes((json.dumps(d,default=str,separators=(",",":"))+"\n").encode())
        tmp.replace(path)
        print(b,len(found),len(section),round(time.monotonic()-start,1),flush=True)

if __name__=="__main__":
    bind(int(sys.argv[1]))
    run(*map(int,sys.argv[2:]))
