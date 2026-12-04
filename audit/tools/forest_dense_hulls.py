"""Specialize the original closed-box checker to the shared geometric hulls in reverse discovery order."""
from hashlib import sha256
import json,sys
from itertools import chain
from forest_joint_clip_production import BASE,sectors
from forest_joint_hulls import FOLDER
from forest_direct_cor_treereceipts import render
from forest_direct_cor_delivery import check_file,digest
from forest_direct_cor_native_tasks import EXTRA
from forest_direct_cor_native import OWN,run
from fractions import Fraction as F

def families():
    inputs=[FOLDER/f"{i:04}.json" for i in range(853)]
    assert all(p.is_file() for p in inputs)
    all_rows=[g for p in reversed(inputs) for g in json.loads(p.read_bytes())["groups"]]
    assert len({e for g in all_rows for e in g["events"]})==sum(len(g["events"]) for g in all_rows)==9433
    work=0;rows=[];batch=0
    for g in all_rows:
        area=sum(150+int(t.rsplit(";",1)[1]) if t[:2]=="c:" else 11+int(t.rsplit(";",1)[1])//3 if t[:2]=="p:" else 4 if t[:2]=="n:" else 1 for t in g["tokens"])
        if rows and work+area>78000:
            yield f"Main_ForestDenseHull{batch:03}",rows
            work=0;rows=[];batch+=1
        rows.append(g);work+=area
    if rows:yield f"Main_ForestDenseHull{batch:03}",rows
def checked():
    original=dict(sectors())
    events={};modules={};costs={}
    for name,rows in families():
        decl=check_file(name,rows,render)
        if not decl:continue
        modules[name]=decl
        for j,g in enumerate(rows):
            bounds=[tuple(map(F,interval)) for interval in g["box"]]
            for e in g["events"]:
                assert e not in events and all(x<=a<=b<=y for (x,y),(a,b) in zip(bounds,original[e],strict=True))
                events[e]=(name,j)
            costs[name,j]=sum(t[0]!="s" for t in g["tokens"])
    return dict(events=events,modules=modules,costs=costs)
def deliver(a,b,exclude_checked=True,private=False):
    native=json.loads((OWN/"direct-manifest.json").read_bytes())
    for file,h in native["files"].items():assert h==digest(OWN/file)
    control=json.loads((OWN/"check-direct-controls.log.json").read_bytes())
    assert control["returncode"]==0 and control["source_sha256"]==digest(OWN/"DirectCorControls.lean")
    known=set()
    if exclude_checked:
        from forest_joint_hull_delivery import coverage
        known=set(coverage(set())["events"])
    books=list(families())[a:b]
    for name,rows in (reversed(books) if private else books):
        group_ids={e for g in rows for e in g["events"]}
        if group_ids<=known:continue
        _,src=render(name,rows)
        assert run(name,src,EXTRA,independent=private),name
        print(name,len(rows),len(group_ids),flush=True)
if __name__=="__main__":deliver(*map(int,sys.argv[1:]))
