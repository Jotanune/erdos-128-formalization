"""Specialize the remaining singletons and store both row addresses of every split."""
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import json,re,sys
from fractions import Fraction as F
from forest_vector_delivery import BASE,HUB,OUT,prepare,compile_book,digest
from forest_joint_panels import joint_events
from forest_joint_last_cells import OUT as LAST,event_ids
from forest_joint_candidate_union import rectangle,inspect_row
from forest_joint_packed import encode

@lru_cache(maxsize=1)
def leaves():
    wanted=event_ids()
    answer={False:[],True:[]}
    for e,box,ev in joint_events():
        if e not in wanted:continue
        p=LAST/f"{e}.json";d=json.loads(p.read_bytes())
        assert e==d["event"] and rectangle(d["box"])==box and sha256(json.dumps(ev,sort_keys=True).encode()).hexdigest()==d["primary"]
        tree=d["tree"]
        if "leaf" in tree: comps=[("",box,tree)]
        else:
            assert set(tree)=={"axis","left","right"} and tree["axis"] in (0,1,3)
            axis=tree["axis"];a,h=box[axis];m=(a+h)/2
            comps=[(key,box[:axis]+((min(u,v),max(u,v)),)+box[axis+1:],tree[key])
                for key,u,v in (("left",a,m),("right",m,h))]
        for key,b,t in comps:
            assert set(t)=={"leaf"}
            row=t["leaf"];inspect_row(b,ev,row)
            assert row["axes"]==[0,1,2]
            answer[d["strong_energy"]].append((dict(events=[e],row=row,part=key),digest(p),e))
    assert list(map(len,answer.values()))==[385,233]
    return answer
def pack(strong,start,width):
    rs=leaves()[strong][start:start+width];n=len(rs);assert n
    name=f"Main_ForestVectorLast{int(strong)}_{start:03}_{n:03}";ns="SparseHalfSuite."+name.removeprefix("Main_Forest")
    s="|".join(encode(g["row"]) for g,_,_ in rs)
    code="\n".join(("import Main_ForestVectorTables","namespace "+ns,"open SparseHalfSuite.Cuts.DirectPanels.DegreeTape",
        'def tape : String:="'+s+'"',f"theorem checked : vectorTable {str(strong).lower()} tape {n}=true:=by native_decide","end "+ns,"#print axioms "+ns+".checked",""))
    return name,ns,rs,code
def index():
    rows={};modules={}
    from forest_vector_native import MANIFEST
    for p in (HUB/"receipts").glob("Main_ForestVectorLast*.json"):
        strong,first,width=map(int,p.stem.removeprefix("Main_ForestVectorLast").split("_"))
        mod,ns,rs,code=pack(bool(strong),first,width)
        rd=json.loads(p.read_bytes())
        assert mod==p.stem and rd["source"]==sha256(code.encode()).hexdigest()==digest(HUB/(mod+".lean"))
        assert rd["olean"]==digest(HUB/(mod+".olean")) and rd["native_build_manifest"]==digest(MANIFEST)
        assert f"'{ns}.checked'" in rd["output"] and digest(OUT/(mod+".log.json"))==rd["native_log"]
        modules[mod]=ns+".checked"
        for k,(g,_,e) in enumerate(rs):rows.setdefault((e,g["part"]),(mod,k))
    return modules,rows
def coverage():
    modules,indexed=index()
    singles={e for e,key in indexed if key==""}
    halves={e for e,key in indexed if key in ("left","right")}
    assert not singles&halves
    joined=set()
    shelf=HUB/"receipts/Main_ForestArchiveLastShelf.json"
    if shelf.is_file():
        from forest_upper_last_shelf import PAIR,pair_spec
        src,events=pair_spec()
        receipt=json.loads(shelf.read_bytes())
        assert digest(HUB/(PAIR+".lean"))==sha256(src.encode()).hexdigest()==receipt["source"]
        assert digest(HUB/(PAIR+".olean"))==receipt["olean"]
        assert "LastPairs.exactPairs'" in receipt["output"]
        assert all((e,"left") in indexed and (e,"right") in indexed for e in events)
        joined.update(events)
    return dict(events=singles|joined,modules=modules,rows=len(indexed),joined=len(joined))
if __name__=="__main__":
    prepare()
    s,start,stop,width=map(int,sys.argv[1:])
    for i in range(start,stop,width):
        if not compile_book(*pack(bool(s),i,min(stop-i,width))):raise SystemExit(1)
