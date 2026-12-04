"""Emit one geometric containment proof for each extra leaf, on its original coordinates."""
import hashlib
import json
from forest_inherited_geometry import BASE, locate

def tables(data):
    entries=data["witnesses"]
    generated={}
    for offset in range(0,len(entries),4):
        name=f"Main_ForestInheritedRows{offset//4:02d}"
        ns="SparseHalfSuite."+name.removeprefix("Main_")
        lines=["import Main_ForestInheritedIndex",f"namespace {ns}","open SparseHalfSuite.Cuts",
               "set_option maxRecDepth 8192","set_option maxHeartbeats 1300000",""]
        decl=[]
        for row in entries[offset:offset+4]:
            family=row["family"]
            assert family in ("pure","neighbour")
            key=f"leaf{row['event']}"
            coords=", ".join(f"({v})" for span in row["box"] for v in span)
            lines += [f"def {key} : OuterRecord := ⟨{coords}⟩",
                      f"theorem {key}_accepted : recordedTerminal {key}.box := by",
                      f"  apply {family}_index {row['index']} (by decide +kernel)",
                      "  intro j;fin_cases j <;> decide +kernel",""]
            decl.append(f"{ns}.{key}_accepted")
        lines += [f"end {ns}",*["#print axioms "+d for d in decl],""]
        generated[name]=("\n".join(lines),decl)
    return generated

def validate(receipts):
    path=BASE/"build/forest-inherited-geometry.json"
    data=json.loads(path.read_text(encoding="utf-8"))
    assert locate()==data
    for name,(contents,theorems) in tables(data).items():
        text=(BASE/"lean_suite"/(name+".lean")).read_text(encoding="utf-8")
        assert text==contents and set(receipts[name]["declarations"])==set(theorems)
    return dict(leaves=data["additional_count"],boxes=len({(r['family'],r['index']) for r in data['witnesses']}),original_leaf_tags=data["by_original_rule"],
                receipt_sha256=hashlib.sha256(path.read_bytes()).hexdigest())

if __name__=="__main__":
    data=locate()
    (BASE/"build/forest-inherited-geometry.json").write_text(json.dumps(data,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8")
    for name,(contents,_) in tables(data).items():
        (BASE/"lean_suite"/(name+".lean")).write_text(contents,encoding="utf-8")
    print(data["additional_count"],data["by_original_rule"])

