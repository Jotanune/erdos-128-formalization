"""Translate exact panel witnesses to independently checked Lean tables."""
from fractions import Fraction
from hashlib import sha256
import json
from forest_direct_batches import BASE,DIRECTORY,BLOCK,version
from forest_supplemental_neighbours import remaining_boxes

CHUNK=32

def term(seq):
    return "⟨"+",".join("("+str(v)+")" for v in seq)+"⟩"

def expression(group):
    w=group["witness"]
    x=term([v for pair in group["box"] for v in pair])
    d="⟨"+term(w["base"])+","+",".join("("+v+")" for v in w["other"])+"⟩"
    return "⟨"+",".join([x,d,term(w["mom"]),str(w["n"])])+"⟩"

def render(block,index,groups):
    namespace=f"SparseHalfSuite.DirectAudit{block:03}_{index:02}"
    module=f"Main_ForestDirectAudit{block:03}_{index:02}"
    rows=[expression(g) for g in groups]
    lines=["import Main_ForestDirectRows","open SparseHalfSuite.Cuts.DirectPanels","namespace "+namespace,
           "set_option maxRecDepth 8192"]
    names=[]
    for j in range(0,len(rows),8):
        name=f"part{j//8}"
        lines.append("def "+name+" : List DirectRow := ["+",\n".join(rows[j:j+8])+"]")
        names.append(name)
    lines += ["def rows : List DirectRow := "+" ++ ".join(names),
              "theorem checked : rows.all DirectRow.check=true:=by native_decide","end "+namespace,
              "#print axioms "+namespace+".checked"]
    return module,"\n".join(lines)+"\n",namespace+".checked"

def receipts(stop):
    for path in sorted(DIRECTORY.glob("*.json")):
        data=json.loads(path.read_bytes());block=data["block"]
        if block>=stop:continue
        for i in range(0,len(data["groups"]),CHUNK):
            groups=data["groups"][i:i+CHUNK]
            yield data,groups,render(block,i//CHUNK,groups)

def generate(stop):
    for _,_,(module,src,_) in receipts(stop):
        path=BASE/"lean_suite"/(module+".lean")
        if not path.exists() or path.read_bytes()!=src.encode():path.write_bytes(src.encode())

def validate(modules):
    indexed={e:(reason,box) for e,reason,box in remaining_boxes()}
    known=set();groups_n=0;panels=0;found=[];stamp=version()
    for data,groups,(module,src,decl) in receipts(10**4):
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
