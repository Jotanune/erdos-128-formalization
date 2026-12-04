"""Specialize the original two price rows on shared rational boxes, with physical containment."""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
import json,re,shutil,sys
from forest_joint_clip_production import BASE,BASELINE,sectors
from forest_joint_shared_witness import OUT as COMMON
from forest_joint_candidate_union import rectangle,inspect_row
from forest_joint_panels import PACKAGE,joint_events
from forest_joint_packed import encode
from forest_vector_native import MANIFEST
from forest_native_run import run,OUT
from forest_native_build import digest

HUB=BASE/"lean_suite"
FLAGS=["--load-dynlib=./libArchiveRat.so","--load-dynlib=./libVectorArchiveIR.so","--plugin=./libVectorArchiveIR.so","-Dinterpreter.prefer_native=true"]
@lru_cache(maxsize=1)
def common():
    original={e:(b,r) for e,b,r in joint_events()}
    pool=[]
    seen=set()
    for path in sorted(COMMON.glob("*.json")):
        d=json.loads(path.read_bytes())
        assert digest(BASE/"build/forest-joint-hulls"/path.name)==d["direct_sha256"]
        for k,r in enumerate(d["rows"]):
            e=r["source"];box=rectangle(r["box"]);row=r["row"]
            ev=original[e][1]
            assert sha256(json.dumps(ev,sort_keys=True).encode()).hexdigest()==r["original_event"] and row["axes"]==[0,1,2]
            inspect_row(box,ev,row)
            for i in r["events"]:
                assert i not in seen and all(l<=a<=b<=h for (l,h),(a,b) in zip(box,original[i][0],strict=True))
                seen.add(i)
            pool.append((r,digest(path),k))
    assert len(seen)==10045 and len(pool)==1499
    return tuple(sorted(pool,key=lambda z:(-len(z[0]["events"]),z[0]["source"])))
def pack(start,width):
    rs=common()[start:start+width]
    assert rs
    n=f"Main_ForestVectorJoint{start:04}_{len(rs):03}";ns="SparseHalfSuite."+n.removeprefix("Main_Forest")
    s="|".join(encode(r["row"]) for r,_,_ in rs)
    src="\n".join(("import Main_ForestVectorTables","namespace "+ns,"open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.DegreeTape",
        'def tape : String:="'+s+'"',f"theorem checked : vectorTable true tape {len(rs)}=true:=by native_decide","end "+ns,"#print axioms "+ns+".checked",""))
    return n,ns,rs,src
def prepare():
    m=json.loads(MANIFEST.read_bytes())
    for name,h in m["files"].items(): assert digest(OUT/name)==h
    assert digest(OUT/"build-manifest.json")==m["compiler_inputs"]
    for mod,hashes in m["modules"].items():
        if mod.startswith("Main_Forest"):
            assert digest(HUB/(mod+".lean"))==hashes["source"] and digest(HUB/(mod+".olean"))==hashes["olean"]
def compile_chunk(start,width):
    prepare()
    return compile_book(*pack(start,width))

def compile_book(name,ns,rs,src):
    receipt=HUB/"receipts"/(name+".json");dest=HUB/(name+".lean");obj=HUB/(name+".olean")
    raw=src.encode()
    if receipt.exists():
        r=json.loads(receipt.read_bytes())
        assert dest.read_bytes()==raw and digest(dest)==r["source"] and digest(obj)==r["olean"] and digest(MANIFEST)==r["native_build_manifest"]
        return True
    copy=OUT/dest.name;copy.write_bytes(raw)
    inputs={"Main_ForestVectorTables":digest(HUB/"Main_ForestVectorTables.olean")}
    rec=run(name,[*FLAGS,"-o",obj.name,dest.name],57,independent=True)
    if rec["returncode"]:return False
    checked=re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]",rec["output"])
    assert len(checked)==1 and checked[0][0]==ns+".checked" and {a.strip() for a in checked[0][1].split(",")} <= {"propext","Quot.sound","Classical.choice","Lean.ofReduceBool"} and "Lean.ofReduceBool" in checked[0][1]
    assert (OUT/dest.name).read_bytes()==raw and digest(HUB/"Main_ForestVectorTables.olean")==inputs["Main_ForestVectorTables"]
    # Install only successfully elaborated specializations inside the production library.
    dest.write_bytes(raw);tmp=obj.with_suffix(".olean.pending");shutil.copyfile(OUT/obj.name,tmp);tmp.replace(obj)
    rd=json.loads((HUB/"receipts/Main_ForestVectorTables.json").read_bytes())
    r=dict(module=name,version=rd["version"],threads=1,timeout_seconds=60,seconds=rec["seconds"],
        source=digest(dest),olean=digest(obj),output=rec["output"],local_import_sha256=inputs,
        native_build_manifest=digest(MANIFEST),native_log=digest(OUT/(name+".log.json")))
    receipt.write_bytes((json.dumps(r,indent=2)+"\n").encode())
    print(name,len(rs),sum(len(row["events"]) for row,_,_ in rs),rec["seconds"],flush=True)
    return True
def coverage():
    found={};modules={};boxes=set()
    for p in (HUB/"receipts").glob("Main_ForestVectorJoint*.json"):
        start,width=map(int,p.stem.removeprefix("Main_ForestVectorJoint").split("_"))
        mod,ns,rs,src=pack(start,width);r=json.loads(p.read_bytes())
        assert mod==p.stem and r["source"]==sha256(src.encode()).hexdigest()==digest(HUB/(mod+".lean"))
        assert r["olean"]==digest(HUB/(mod+".olean")) and r["native_build_manifest"]==digest(MANIFEST)
        assert f"'{ns}.checked'" in r["output"] and r["native_log"]==digest(OUT/(mod+".log.json"))
        modules[mod]=ns+".checked"
        for k,(g,h,j) in enumerate(rs):
            boxes.add((h,j))
            for e in g["events"]:found.setdefault(e,(mod,k))
    return dict(events=found,modules=modules,boxes=len(boxes))
if __name__=="__main__":
    start,stop,width=map(int,sys.argv[1:])
    for first in range(start,stop,width):
        size=min(stop-first,width)
        if not compile_chunk(first,size):
            raise SystemExit(1)
