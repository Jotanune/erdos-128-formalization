"""Compact typed rational slabs; replay complete per-box certificates in native arithmetic."""
from fractions import Fraction as F
from hashlib import sha256
import json
from forest_joint_panels import BASE,joint_events
from forest_joint_batches import FOLDER,BLOCK,inputs
from forest_joint_tables import records

SYMBOLS={"vacant":"0","one":"1","capacity":"2","lowerHalf":"3","tail":"4","flip":"5","upperHalf":"6"}

def token(rule):
    if isinstance(rule,str):return SYMBOLS[rule]
    assert rule[0]=="mixed" and len(rule)==4
    return ":".join(map(str,rule[1:]))

def encode(row):
    def seq(xs):return ",".join(map(str,xs))
    def grid(slabs):return "@".join(seq((hi,{"low":"l","high":"h","crossing":"c"}[piece],token(a),token(b))) for hi,piece,a,b in slabs)
    energy=row["energy"]
    return ";".join([seq(v for pair in row["region"] for v in pair),seq(energy["base"]),seq(energy["other"]),
                     *(seq(c) for c in row["coefficients"]),"1" if row["fixed"] else "0",
                     *(grid(slabs) for slabs in row["grids"]),str(energy["n"])])

def render(block,k,rows):
    tag=f"{block:03}_{k:03}";name="Main_ForestJointPacked"+tag
    ns="SparseHalfSuite.JointPacked"+tag
    data="|".join(encode(r) for r in rows)
    return name,ns+".checked","\n".join(("import Main_ForestJointDecode",
        "open SparseHalfSuite.Cuts.DirectPanels.DegreeTape","namespace "+ns,
        'def data : String:="'+data+'"',f"theorem checked : jointTableCheck data {len(rows)}=true:=by native_decide",
        "end "+ns,"#print axioms "+ns+".checked",""))

def batches(block):
    path=FOLDER/f"{block:04}.json"
    record=json.loads(path.read_bytes());assert record["block"]==block
    single={row['event'] for row,_ in records()}
    rows=[row for row in record["rows"] if row["event"] not in single]
    current=[];load=0;k=0
    for row in rows:
        charge=sum(len(xs) for xs in row["grids"])
        if current and (len(current)>=6 or load+charge>144):
            yield current,render(block,k,current);current=[];load=0;k+=1
        current.append(row);load+=charge
    if current:yield current,render(block,k,current)

def generate(block,limit=None):
    for k,(rows,(name,dec,code)) in enumerate(batches(block)):
        if limit is not None and k>=limit:break
        path=BASE/"lean_suite"/(name+".lean")
        if not path.exists() or path.read_bytes()!=code.encode():path.write_bytes(code.encode())

def validate(modules):
    from forest_direct_subdivision import residual
    wanted={name for name in modules if name.startswith("Main_ForestJointPacked")}
    blocks=sorted({int(n.removeprefix("Main_ForestJointPacked").split("_")[0]) for n in wanted})
    inputs_hash=inputs();verified={};names=set();panels=0;energies=0
    for block in blocks:
        raw=json.loads((FOLDER/f"{block:04}.json").read_bytes());assert raw["sources"]==inputs_hash
        for rows,(name,decl,code) in batches(block):
            if name not in wanted:continue
            assert decl in modules[name]["declarations"] and modules[name]["source"]==sha256(code.encode()).hexdigest()
            names.add(name)
            for row in rows:
                assert row["event"] not in verified
                verified[row["event"]]=row
                panels+=sum(len(s) for s in row["grids"]);energies+=row["energy"]["n"]
    assert names==wanted
    left={i for i,tag,_ in residual() if tag=="momentos_conjuntos"}
    assert verified.keys()<=left and not {r["event"] for r,_ in records()}&verified.keys()
    found=set()
    for e,box,event in joint_events():
        if e not in verified:continue
        row=verified[e]
        assert row["archive_event_hash"]==sha256(json.dumps(event,sort_keys=True).encode()).hexdigest()
        assert tuple(tuple(map(F,ab)) for ab in row["region"])==box and row["coefficients"]==event["coefficients"]
        assert row["fixed"]==event.get("upper_price",False)
        assert [F(row["energy"]["base"][i]) for i in (5,14)]==list(map(F,event["ceilings"]))
        found.add(e)
    assert found==set(verified)
    return dict(leaves=len(found),boxes=len(found),degree_intervals=panels,energy_intervals=energies,modules=sorted(names),blocks=blocks)
if __name__=="__main__":
    import sys
    generate(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else None)
