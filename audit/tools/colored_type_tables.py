"""Emit the two integer summands over each of the 5,927 marked refinements."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

SUITE=Path(__file__).resolve().parents[1]
def generate(write=False, pilot=False):
    data=json.loads((SUITE/"build/colored-per-type.json").read_bytes())
    proofs=data["proofs"]
    seen=0
    results={}
    for index,key in enumerate(sorted(proofs),1):
        if pilot and index>1:break
        info=proofs[key]
        rows=data["summands_by_type"][key]
        bound=Fraction(info["ceiling"])*data["scale"]
        assert bound.denominator==1 and bound<0
        assert data["upper_numerators"][key]==[a+max(rs) for a,rs in rows]
        assert max(data["upper_numerators"][key])==bound
        assert len(rows)==1031 and sum(len(r) for _,r in rows)==5927
        module=f"Main_ColoredTable{index:02}"
        ns=f"SparseHalfSuite.ColoredCuts.Table{index:02}"
        lines=["import Main_ColoredArithmetic",f"namespace {ns}","set_option maxRecDepth 8192",
               "set_option maxHeartbeats 1600000",f"def ceiling : Int := {bound.numerator}",
               "theorem strict : ceiling<0 := by decide"]
        claims=["strict"]
        for pos in range(0,len(rows),48):
            block=rows[pos:pos+48]
            name=f"fibre{pos//48:02}"
            literal=",\n   ".join(f"⟨{a},[{','.join(map(str,rs))}]⟩" for a,rs in block)
            lines.extend(["",f"def {name} : List DualFibre :=\n  [{literal}]",
                          f"theorem {name}_checked : {name}.all (withinCeiling ceiling)=true := by decide"])
            claims.append(name+"_checked")
        lines.append("end "+ns)
        lines.extend(f"#print axioms {ns}.{claim}" for claim in claims)
        text="\n".join(lines)+"\n"
        p=SUITE/"lean_suite"/(module+".lean")
        if write and (not p.exists() or p.read_text(encoding="utf-8")!=text):
            p.write_bytes(text.encode())
        assert p.read_text(encoding="utf-8")==text
        results[module]={"proof":key,"type_order":"0 through 1030","refinements":5927,"ceiling":info["ceiling"],
                         "sha256":sha256(p.read_bytes()).hexdigest(),"declarations":claims}
        seen+=sum(len(group) for _,group in rows)
    if not pilot:
        assert seen==100759
        path=SUITE/"build/colored-kernel-tables.json"
        s={"source_sha256":sha256((SUITE/"build/colored-per-type.json").read_bytes()).hexdigest(),
           "scale":data["scale"],"marked_bounds":seen,"modules":results}
        if write:path.write_text(json.dumps(s,indent=2)+"\n",encoding="utf-8")
        assert json.loads(path.read_bytes())==s
    return results

if __name__=="__main__":
    print(len(generate("--write" in sys.argv,"--pilot" in sys.argv)))
