"""Encode checked midpoint trees and bind every root to its historical event."""
from fractions import Fraction
from hashlib import sha256
import json
from forest_direct_packed import pack
from forest_direct_subdivision import cuts,residual
from forest_subdivision_batches import FOLDER,BLOCK,BASE,stamp

def encode_tree(box,node):
    if "leaf" in node:
        assert set(node)=={"leaf"}
        record=node["leaf"]
        return "!"+pack({"box":box,"witness":record}),1,record["n"]
    assert set(node)=={"axis","left","right"} and node["axis"] in range(4)
    left,right=cuts(box,node["axis"])
    l,nl,pl=encode_tree(left,node["left"])
    r,nr,pr=encode_tree(right,node["right"])
    return "#".join((str(node["axis"]),l,r)),nl+nr,pl+pr

def render(index,entries):
    name=f"Main_ForestSubdivisionPacked{index:03}"
    ns=f"SparseHalfSuite.DirectSubdivided{index:03}"
    data="|".join(s for event,box,s,n,p in entries)
    code="\n".join(("import Main_ForestSplitDecode","open SparseHalfSuite.Cuts.DirectPanels",
        "namespace "+ns,'def data : String := "'+data+'"',
        f"theorem checked : splitTableCheck data {len(entries)}=true:=by native_decide",
        "end "+ns,"#print axioms "+ns+".checked",""))
    return name,ns+".checked",code

def batches():
    rows=[]; total=0; index=0; pin=stamp()
    for block,path in enumerate(sorted(FOLDER.glob("*.json"))):
        rec=json.loads(path.read_bytes())
        assert rec["block"]==block and rec["stamp"]==pin
        for row in rec["rows"]:
            box=tuple(tuple(map(Fraction,ab)) for ab in row["region"])
            tree,count,panels=encode_tree(box,row["tree"])
            region=",".join(str(x) for ab in box for x in ab)
            if rows and (len(rows)>=144 or total+panels>(8000 if index==0 else 20000)):
                yield rows,render(index,rows)
                rows=[];total=0;index+=1
            rows.append((row["event"],box,region+"@"+tree,count,panels))
            total+=panels
    if rows:yield rows,render(index,rows)

def generate(limit=None):
    for k,(rows,(name,decl,code)) in enumerate(batches()):
        if limit is not None and k>=limit:break
        path=BASE/"lean_suite"/(name+".lean")
        if not path.exists() or path.read_bytes()!=code.encode():path.write_bytes(code.encode())

def validate(modules):
    indexed={e:box for e,tag,box in residual() if tag=="momentos_directos"}
    covered=set();found=[];tips=0;panels=0
    for rows,(name,decl,code) in batches():
        if name not in modules:continue
        r=modules[name]
        assert decl in r["declarations"] and r["source"]==sha256(code.encode()).hexdigest()
        found.append(name)
        for e,box,_,n,p in rows:
            assert e not in covered and box==indexed[e] and 2<=n<=4
            covered.add(e);tips+=n;panels+=p
    return dict(leaves=len(covered),boxes=len(covered),terminal_boxes=tips,panels=panels,
                original_leaf_tags={"momentos_directos":len(covered)},modules=found)

if __name__=="__main__":
    import sys
    generate(int(sys.argv[1]) if len(sys.argv)>1 else None)
