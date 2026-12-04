"""Keep rational table literals compact enough to check sizeable batches on one Lean thread."""
from fractions import Fraction
from hashlib import sha256
import json
from forest_direct_batches import BASE,DIRECTORY,version
from forest_supplemental_neighbours import remaining_boxes

CHUNK=160

def pack(group):
    w=group["witness"]
    vectors=([x for pair in group["box"] for x in pair],w["base"],w["other"],w["mom"])
    return ";".join([*(",".join(map(str,v)) for v in vectors),str(w["n"])])

def source(block,index,groups):
    tag=f"{block:03}_{index:02}"
    module="Main_ForestDirectPacked"+tag
    namespace="SparseHalfSuite.DirectPacked"+tag
    data="|".join(pack(g) for g in groups)
    lines=["import Main_ForestDirectDecode","open SparseHalfSuite.Cuts.DirectPanels","namespace "+namespace,
           "def table : String := \""+data+"\"",
           f"theorem checked : directTableCheck table {len(groups)}=true:=by native_decide",
           "end "+namespace,"#print axioms "+namespace+".checked"]
    return module,"\n".join(lines)+"\n",namespace+".checked"

def receipts(stop):
    for path in sorted(DIRECTORY.glob("*.json")):
        data=json.loads(path.read_bytes());block=data["block"]
        if block!=3 or block>=stop:continue
        for i in range(0,len(data["groups"]),CHUNK):
            groups=data["groups"][i:i+CHUNK]
            yield data,groups,source(block,i//CHUNK,groups)

    group_no=0; panels=0; batch=[]
    stamp=version()
    for path in sorted(DIRECTORY.glob("*.json")):
        data=json.loads(path.read_bytes());block=data["block"]
        if not 4<=block<stop:continue
        assert data["inputs"]==stamp
        for group in data["groups"]:
            n=group["witness"]["n"]
            if batch and (len(batch)>=448 or panels+n>8800):
                yield {"inputs":stamp},batch,source(200+group_no,0,batch)
                batch=[];panels=0;group_no+=1
            batch.append(group);panels+=n
    if batch:
        yield {"inputs":stamp},batch,source(200+group_no,0,batch)

def generate(stop):
    for _,_,(module,src,_) in receipts(stop):
        path=BASE/"lean_suite"/(module+".lean")
        if not path.exists() or path.read_bytes()!=src.encode():path.write_bytes(src.encode())

def validate(modules):
    from forest_direct_tables import receipts as explicit
    from itertools import chain
    indexed={e:(reason,box) for e,reason,box in remaining_boxes()}
    known=set();groups_n=0;panels=0;found=[];stamp=version()
    for data,groups,(module,src,decl) in chain(explicit(3),receipts(137)):
        if module not in modules:continue
        assert data["inputs"]==stamp
        assert sha256(src.encode()).hexdigest()==modules[module]["source"] and decl in modules[module]["declarations"]
        found.append(module)
        for group in groups:
            cover=[[Fraction(v) for v in pair] for pair in group["box"]]
            groups_n+=1;panels+=group["witness"]["n"]
            for event in group["events"]:
                assert event not in known
                known.add(event)
                assert all(a<=c<=d<=b for (a,b),(c,d) in zip(cover,indexed[event][1]))
    return {"leaves":len(known),"boxes":groups_n,"panels":panels,"modules":found}

if __name__=="__main__":
    import sys
    generate(int(sys.argv[1]))
