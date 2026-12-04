"""Close the last original joint rectangles independently of the shared fibers."""
from forest_efficiency_worker import bind
from forest_joint_clip_production import BASE,BASELINE
from forest_joint_candidate_union import OUT as UNION,inspect_row,rectangle
from forest_joint_rescue_search import candidate
from forest_joint_panels import joint_events
from hashlib import sha256
from pathlib import Path
import json,time,sys
OUT=BASE/"build/forest-joint-last-cells"
def event_ids():
    source=json.loads(BASELINE.read_bytes())
    ids={e for group in source["classes"] if group["mechanism"]=="momentos_conjuntos" for e in group["events"]}
    for folder,key in (("forest-joint-hulls","groups"),("forest-joint-common-witness","rows")):
        files=list((BASE/"build"/folder).glob("*.json"))
        assert len(files)==853
        for p in files:
            for g in json.loads(p.read_bytes())[key]:ids.difference_update(g["events"])
    assert len(ids)==590
    return ids
def main():
    ids=event_ids()
    received=json.loads(UNION.read_bytes())
    OUT.mkdir(exist_ok=True)
    total=0;direct=0
    for e,box,ev in joint_events():
        if e not in ids:continue
        dst=OUT/f"{e}.json"
        if dst.is_file():continue
        rel,j,hash0,*_=received["events"][str(e)]
        assert sha256(json.dumps(ev,sort_keys=True).encode()).hexdigest()==hash0
        src=BASE/rel
        assert sha256(src.read_bytes()).hexdigest()==received["sources"][rel]
        rec=json.loads(src.read_bytes());original=rec.get("rows",[rec])[j]
        strong="tree" in original
        if original.get("axes")==[0,1,2]:tree={"leaf":original}
        elif strong:tree=original["tree"]
        else:tree=None
        if tree is None or "leaf" not in tree:
            new=candidate(box,ev)
            if new:tree={"leaf":new};strong=True
        if tree is None:
            # Plain archive rows keep the original (derived-coordinate) degree method.
            tree={"plain":original}
        if "leaf" in tree:inspect_row(box,ev,tree["leaf"]);direct+=1
        data=dict(event=e,box=box,primary=hash0,old=rel,input_hash=received["sources"][rel],strong_energy=strong,tree=tree)
        tmp=dst.with_suffix(".tmp");tmp.write_bytes((json.dumps(data,default=str,separators=(",",":"))+"\n").encode());tmp.replace(dst)
        total+=1
    print(total,direct,flush=True)
if __name__=="__main__":bind(14);main()
