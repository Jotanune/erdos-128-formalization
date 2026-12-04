"""Check the frozen outer and pure groups over a rational interval of thresholds."""
from pathlib import Path
import re
from forest_guard_boxes import BASE
from census import sha

def generate(write):
    modules = {}
    root=BASE/"lean_suite"
    def keep(name, lines, declarations):
        source=("\n".join(lines)+"\n").encode()
        target=root/(name+".lean")
        if write and (not target.is_file() or target.read_bytes()!=source):
            target.write_bytes(source)
        assert target.read_bytes()==source
        modules[name]={"source":sha(target),"declarations":declarations}
    for kind in ("Outer","Pure"):
        if kind=="Outer":
            fn="fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh)"
        else:
            fn="fun b : OuterRecord=>b.pureBand bandBottom bandTop"
        imports=[]; names=[]
        for path in sorted(root.glob(f"Main_Forest{kind}Rows[0-9][0-9].lean")):
            num=path.stem[-2:]; name=f"Main_Forest{kind}Band{num}"
            ns=f"SparseHalfSuite.{kind}Band{num}";imports.append(name)
            lines=["import "+path.stem,"import Main_ForestPureThreshold","open SparseHalfSuite.Cuts", "namespace "+ns,"set_option maxHeartbeats 1500000","set_option maxRecDepth 8192"]
            decl=[]
            for stem in re.findall(r"^def (rows\d+) : List",path.read_text(encoding="utf-8"),re.M):
                identifier=ns+"."+stem
                lines.append(f"theorem {stem} : SparseHalfSuite.Forest{kind}Rows{num}.{stem}.all ({fn})=true := by decide +kernel")
                decl.append(identifier);names.append(identifier)
            keep(name,lines+["end "+ns]+["#print axioms "+d for d in decl],decl)
        name="Main_Forest"+kind+"BandAccepted"; ns=f"SparseHalfSuite.{kind}Band"
        lines=["import "+m for m in imports]+["import Main_Forest"+kind+"Accepted","open SparseHalfSuite.Cuts SparseHalfSuite.Forest",
            "namespace "+ns,f"theorem all_rows : Forest{kind}Accepted.records.all ({fn})=true := by",
            f"  simp only [Forest{kind}Accepted.records,List.all_append,"+",\n    ".join(names)+",Bool.and_self]"]
        lines += [f"theorem all_thresholds (b : OuterRecord) (member : b∈Forest{kind}Accepted.records) {{T : ℚ}} (low : bandBottom≤T) (high : T≤bandTop)",
            "    {x z i L : ℝ} (point : InBox (coord4 x z i L) b.box) : "
            +("¬ForestOuter T x z i L" if kind=="Outer" else "ForestOuter T x z i L → ¬PureOuter T x z")+" := by",
            "  have row:=(List.all_eq_true.mp all_rows) b member"]
        if kind=="Outer":lines += ["  change (b.excludes bandBottom && decide (b.zl≤b.zh))=true at row","  simp only [Bool.and_eq_true] at row","  obtain ⟨check,order⟩:=row","  exact record_excludes b T (outer_test_mono b low (of_decide_eq_true order) check) point"]
        else:lines += ["  exact pure_record_excludes b T (pure_band_sound b low high row) point"]
        if kind=="Outer":lines=[l.replace("(high : T≤bandTop)","(_high : T≤bandTop)") for l in lines]
        decl=[ns+".all_rows",ns+".all_thresholds"]
        keep(name,lines+["end "+ns]+["#print axioms "+d for d in decl],decl)
    return modules

if __name__=="__main__":
    print(len(generate(True)))
