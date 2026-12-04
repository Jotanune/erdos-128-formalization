"""Try one archived pair of dual rows on a rectangle containing multiple required leaves."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys,time
from forest_efficiency_worker import bind
from forest_joint_clip_production import BASE,BASELINE
from forest_joint_hulls import fibers,FOLDER as DIRECT
from forest_joint_panels import PACKAGE,joint_events
from forest_joint_rescue_search import candidate
from forest_joint_candidate_union import inspect_row

OUT=BASE/"build/forest-joint-common-witness"
def hull(group):
    assert group
    return tuple((min(b[i][0] for _,b in group),max(b[i][1] for _,b in group)) for i in range(4))

def search(group,original,metrics):
    if len(group)<2:return
    box=hull(group)
    assert all(b[1:]==box[1:] for _,b in group)
    # A row's inequalities are re-evaluated with these new bounds. Its archived
    # charge vector, ceilings and the original choice of price remain identifiable.
    for index in dict.fromkeys((len(group)//2,0,len(group)-1)):
        origin,prior=group[index];event=original[origin]
        metrics["attempts"]+=1
        found=candidate(box,event)
        if found:
            inspect_row(box,event,found)
            yield dict(events=[e for e,_ in group],source=origin,
                original_event=sha256(json.dumps(event,sort_keys=True).encode()).hexdigest(),
                box=box,row=found)
            return
    if len(group)>2:
        mid=len(group)//2
        yield from search(group[:mid],original,metrics)
        yield from search(group[mid:],original,metrics)

def run(start,stop,budget):
    all_rows=fibers()
    originals={e:r for e,_,r in joint_events()}
    received=json.loads((BASE/"build/forest-joint-candidate-union.json").read_bytes())
    assert received["represented"]==received["target"]==20076 and not received["missing"]
    pin={p.name:sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),BASELINE,PACKAGE,Path(__file__).with_name("forest_joint_rescue_search.py"))}
    OUT.mkdir(exist_ok=True);start_time=time.monotonic()
    for i,group in enumerate(all_rows[start:stop],start):
        if time.monotonic()-start_time>=budget:break
        covered=DIRECT/f"{i:04}.json";dst=OUT/f"{i:04}.json"
        if not covered.is_file():continue
        parent=sha256(covered.read_bytes()).hexdigest()
        if dst.exists():
            old=json.loads(dst.read_bytes());assert old["pins"]==pin and old["direct_sha256"]==parent;continue
        used={e for row in json.loads(covered.read_bytes())["groups"] for e in row["events"]}
        todo=[r for r in group if r[0] not in used]
        stats={"attempts":0};rows=list(search(todo,originals,stats)) if len(todo)>1 else []
        ids=[e for record in rows for e in record["events"]];assert len(ids)==len(set(ids)) and set(ids)<={e for e,_ in todo}
        record=dict(pins=pin,direct_sha256=parent,inspected=[e for e,_ in todo],rows=rows,stats=stats)
        tmp=dst.with_suffix(".tmp");tmp.write_bytes((json.dumps(record,default=str,separators=(",",":"))+"\n").encode());tmp.replace(dst)
        print(i,len(todo),len(ids),len(rows),stats["attempts"],round(time.monotonic()-start_time,1),flush=True)

if __name__=="__main__":
    bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
