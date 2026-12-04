"""Translate the coarsened rational boxes verbatim into small kernel computations."""
import hashlib
import json
from pathlib import Path
from forest_guard_boxes import BASE

def rational(src):
    return "("+src+")" if "/" in src else src

def generate(write, pure=False):
    kind="Pure" if pure else "Outer"
    method="pureTest" if pure else "excludes"
    path=BASE/"build"/("forest-pure-groups.json" if pure else "forest-guard-groups.json")
    data=json.loads(path.read_text(encoding="utf-8"))
    group=data["groups"]
    records={}
    all_rows=[]
    for offset in range(0,len(group),32):
        number=offset//32
        module=f"Main_Forest{kind}Rows{number:02d}"
        ns=f"SparseHalfSuite.Forest{kind}Rows{number:02d}"
        lines=[f"import Main_Forest{kind}Table",f"namespace {ns}","open SparseHalfSuite.Cuts",
               "set_option maxRecDepth 8192","set_option maxHeartbeats 900000",""]
        statements=[]
        for start in range(offset,min(offset+32,len(group)),4):
            chunk=group[start:start+4];stem=f"rows{start:03d}"
            lines.append(f"def {stem} : List OuterRecord := [")
            boxes=["  ⟨"+", ".join(rational(q) for edge in row["box"] for q in edge)+"⟩" for row in chunk]
            lines.append(",\n".join(boxes)+"]")
            name=stem+"_exclude"
            lines.append(f"theorem {name} : {stem}.all (fun b=>b.{method} (49/2000))=true := by decide +kernel")
            lines.append("")
            statements.append(ns+"."+name)
            all_rows.append(ns.split(".")[-1]+"."+stem)
        lines.append("end "+ns)
        lines.extend("#print axioms "+s for s in statements)
        body=("\n".join(lines)+"\n").encode()
        target=BASE/"lean_suite"/(module+".lean")
        if write and (not target.is_file() or target.read_bytes()!=body):
            target.write_bytes(body)
        assert target.read_bytes()==body
        records[module]=dict(offset=offset,count=min(32,len(group)-offset),
            source_sha256=hashlib.sha256(body).hexdigest(),declarations=statements)
    collection="Main_Forest"+kind+"Accepted"
    ns="SparseHalfSuite.Forest"+kind+"Accepted"
    lines=["import "+m for m in records]+["import Main_ForestGlobalReader",
        "open SparseHalfSuite.Cuts SparseHalfSuite.Forest","namespace "+ns,"",
        "def records : List OuterRecord :=\n  "+" ++\n  ".join(all_rows),
        f"\ntheorem all_excluded : records.all (fun b=>b.{method} (49/2000))=true := by",
        "  simp only [records,List.all_append,"+",\n    ".join(n+"_exclude" for n in all_rows)+",Bool.and_self]","",
        "theorem physical_exclusion (b : OuterRecord) (member : b∈records) {x z i L : ℝ}",
        "    (inside : InBox (coord4 x z i L) b.box) : "+
        ("ForestOuter (49/2000) x z i L → ¬PureOuter (49/2000) x z" if pure else "¬ForestOuter (49/2000) x z i L")+" := by",
        "  simpa only [Rat.cast_div,Rat.cast_ofNat] using "+("pure_record_excludes" if pure else "record_excludes")+
        " b (49/2000) ((List.all_eq_true.mp all_excluded) b member) inside","",
        "end "+ns,"#print axioms "+ns+".all_excluded","#print axioms "+ns+".physical_exclusion"]
    body=("\n".join(lines)+"\n").encode()
    target=BASE/"lean_suite"/(collection+".lean")
    if write and (not target.is_file() or target.read_bytes()!=body):
        target.write_bytes(body)
    assert target.read_bytes()==body
    return records

if __name__=="__main__":
    import sys
    print(len(generate(True,sys.argv[1:]==["--pure"])))
