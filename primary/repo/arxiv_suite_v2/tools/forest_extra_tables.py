"""Emit and verify the subdivision witnesses against the cut used by the forest."""
from hashlib import sha256
import json
from forest_extra_pure import BASE, data

def payload(row):
    coord=[f"({a})" for h in row["xz"] for a in h]
    return "(⟨"+", ".join([*coord,"1/25","2/47","0","1"])+"⟩, "+row["tree"]+")"

def generate(src,write=False):
    chunks=[];active=[];cost=0
    for row in src["groups"]:
        work=row["tree"].count(".leaf")
        if active and cost+work>56:
            chunks.append(active);active=[];cost=0
        active.append(row);cost+=work
    if active:chunks.append(active)
    root=BASE/"lean_suite"
    declarations={}
    def emit(module,lines,decl):
        raw=("\n".join(lines+["#print axioms "+d for d in decl])+"\n").encode()
        target=root/(module+".lean")
        if write and (not target.is_file() or target.read_bytes()!=raw):target.write_bytes(raw)
        assert target.read_bytes()==raw
        declarations[module]=decl
    for n,chunk in enumerate(chunks):
        mod=f"Main_ForestExtraPure{n:03}"
        ns=f"SparseHalfSuite.ExtraPure{n:03}"
        lines=["import Main_ForestPureSubdivision",f"namespace {ns}","open SparseHalfSuite.Cuts",
               "set_option maxHeartbeats 1500000","set_option maxRecDepth 8192"]
        blocks=[];ds=[]
        for i in range(0,len(chunk),4):
            name=f"rows{i:03}"
            blocks.append(name)
            lines.extend([f"def {name}: List (OuterRecord × PureTree) := [",
                          ",\n".join("  "+payload(r) for r in chunk[i:i+4])+"]",
                          f"theorem {name}_checked : {name}.all (fun p=>p.2.check p.1)=true := by decide +kernel"])
            ds.append(ns+"."+name+"_checked")
        lines+=["def records : List (OuterRecord × PureTree):="+" ++ ".join(blocks),
                "theorem all_checked : records.all (fun p=>p.2.check p.1)=true := by",
                "  simp only [records,List.all_append,"+",".join(b+"_checked" for b in blocks)+",Bool.and_self]","end "+ns]
        ds.append(ns+".all_checked");emit(mod,lines,ds)
    mod="Main_ForestSupplementalBand"
    names=[f"ExtraPure{n:03}" for n in range(len(chunks))]
    ns="SparseHalfSuite.Cuts"
    lines=[f"import {m}" for m in declarations]+["import Main_ForestBandCertificates","namespace "+ns,"open Forest Minimum",
        "def supplementalRecords : List (OuterRecord × PureTree):="+" ++ ".join(n+".records" for n in names),
        "theorem supplemental_checked : supplementalRecords.all (fun p=>p.2.check p.1)=true := by",
        "  simp only [supplementalRecords,List.all_append,"+",".join(n+".all_checked" for n in names)+",Bool.and_self]",
        "def SupplementalBand (box : Box) : Prop:=∃ b tr,(b,tr)∈supplementalRecords ∧ BoxWithin box b.box",
        "theorem supplemental_band_sound {box : Box} (w : SupplementalBand box) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : MixedBox T box := by",
        "  obtain ⟨b,tr,member,sub⟩:=w;intro x z i L point phys pure neigh",
        "  exact pure_subdivision_sound tr b (List.all_eq_true.mp supplemental_checked _ member) lo hi x z i L (inherits_box sub point) phys pure neigh",
        "end "+ns]
    emit(mod,lines,[ns+".supplemental_checked",ns+".supplemental_band_sound"])
    return declarations

def validate(modules):
    receipt=BASE/"build/forest-extra-pure.json"
    d=data()
    assert d==json.loads(receipt.read_bytes())
    for module,names in generate(d).items():
        assert set(names)==set(modules[module]["declarations"])
    return {"leaves":d["additional"],"boxes":len(d["groups"]),"original_leaf_tags":d["old_labels"],
            "receipt_sha256":sha256(receipt.read_bytes()).hexdigest()}

if __name__=="__main__":
    d=json.loads((BASE/"build/forest-extra-pure.json").read_bytes())
    print(len(generate(d,True)))
