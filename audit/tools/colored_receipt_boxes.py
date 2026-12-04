"""Reconcile closed leaves with their incoming boxes and the applicable exact dual receipts."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

SUITE = Path(__file__).resolve().parents[1]
ARCHIVE = SUITE.parent / "agent_489_boxes"
AXES = ("x", "j_param", "i", "L")
FIXED = {"pending_123.json", "round2_survivors.json", "round3_survivors.json", "round3_verified_coverage.json"}
def source(name):
    if name not in FIXED and not re.fullmatch(r"round3_cert_[0-9a-z_.]+\.json",name):
        raise ValueError(name)
    data = (ARCHIVE/name).read_bytes()
    return json.loads(data), sha256(data).hexdigest()

def box(raw):
    out = tuple(tuple(map(Fraction,p)) for p in raw)
    assert len(out)==4 and all(len(p)==2 and p[0]<=p[1] for p in out)
    return out

def rational(q):
    return str(q.numerator) if q.denominator==1 else f"({q.numerator}/{q.denominator})"

def rectangle(b):
    assert all(lo>=0 for lo,hi in b)
    ratio=lambda q:f"⟨{q.numerator},{q.denominator}⟩"
    return "⟨"+",".join(f"({ratio(lo)},{ratio(hi)})" for lo,hi in b)+"⟩"

def contents(index, parent, keys, floors, ceilings):
    ns = f"Group{index:02}"
    lines = ["import Main_ColoredBatch", "namespace SparseHalfSuite.ColoredCuts."+ns,
             "noncomputable section", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 1600000", "", "def parent : WindowBox := "+rectangle(parent)]
    declarations = []
    for pos in range(0,len(keys),24):
        name=f"cells{pos//24:02}"
        literal=",\n   ".join(rectangle(b) for _,b in keys[pos:pos+24])
        lines.extend(["",f"def {name} : List WindowBox :=\n  [{literal}]",
                      f"theorem {name}_included : {name}.all (fun c=>boxCover c parent)=true := by decide"])
        declarations.append(name+"_included")
    conditions = [f"({rational(ceiling)}:ℚ)<0 ∧ 0<({rational(floor)}:ℚ)" for floor,ceiling in zip(floors,ceilings)]
    lines.extend(["","theorem strict_receipts : "+" ∧ ".join("("+c+")" for c in conditions)+" := by norm_num",
                  "end","end SparseHalfSuite.ColoredCuts."+ns])
    declarations.append("strict_receipts")
    lines.extend("#print axioms SparseHalfSuite.ColoredCuts."+ns+"."+d for d in declarations)
    return "\n".join(lines)+"\n"

def run(write=False):
    inputs = {}
    def load(name):
        data, inputs[name] = source(name)
        return data
    incoming = load("round2_survivors.json")
    published = load("round3_verified_coverage.json")
    survivors = load("round3_survivors.json")["origins"]
    origins = load("pending_123.json")
    by_key, origin_of = {}, {}
    for origin,item in incoming.items():
        for tile,leaves in item["tiles"].items():
            for leaf in leaves:
                key=f"{tile}/{leaf['parent']}/{leaf['path'] or '-'}"
                assert key not in by_key
                by_key[key]=box(leaf[k] for k in AXES)
                origin_of[key]=origin
    assert len(by_key)==4075 and len(incoming)==19
    seen, groups, used = set(), [], set()
    for phase,batches in published["covered"].items():
        for batch in batches:
            origin=batch["origin"]
            members=batch["members"]
            refs=batch["templates"]
            assert set(refs) in ({"any"},{"small","large"})
            assert len(members)==len(set(members)) and not seen.intersection(members)
            seen.update(members)
            data=[(key,by_key[key]) for key in members]
            assert all(origin_of[key]==origin for key in members)
            parent=box(origins[int(origin)][0] if batch["box"] is None else batch["box"])
            assert all(a<=c<=d<=b for _,v in data for (a,b),(c,d) in zip(parent,v))
            if batch["box"] is not None:
                assert parent==tuple((min(v[i][0] for _,v in data),max(v[i][1] for _,v in data)) for i in range(4))
            proofs = []
            for regime,name in refs.items():
                cert=load(name)
                rows=[(k,v) for k,v in published["proofs"].items() if v["path"]==name and v["box"]==batch["box"]]
                (rid,receipt),=rows
                assert cert["branch"]==regime and receipt["sha256"]==inputs[name] and receipt["types"]==1031
                if batch["box"] is None:
                    assert cert["case"]==origin and "box_override" not in cert
                assert len(cert["ldl"])==63 and cert["factor_den"]>0 and cert["mult_den"]>0
                pivots=[]
                for matrix in cert["ldl"]:
                    for row,values in enumerate(matrix):
                        assert len(values)==row+1 and values[-1]>0
                        pivots.append(Fraction(values[-1],cert["factor_den"])**2)
                assert min(pivots)==Fraction(receipt["min_LDL_pivot"])
                assert all(isinstance(weight,int) and weight>=0 for group in cert["linear"] for _,_,weight in group)
                assert all(isinstance(weight,int) and weight>=0 for group in cert.get("extra",[]) for weight in group)
                assert Fraction(receipt["bound"])<0
                used.add(rid)
                proofs.append({"id":rid,"regime":regime,"ceiling":receipt["bound"],"minimum_pivot":receipt["min_LDL_pivot"]})
            index=len(groups)+1
            module=f"Main_ColoredBoxes{index:02}"
            text=contents(index,parent,data,[Fraction(p["minimum_pivot"]) for p in proofs],[Fraction(p["ceiling"]) for p in proofs])
            file=SUITE/"lean_suite"/(module+".lean")
            if write and (not file.exists() or file.read_text(encoding="utf-8")!=text):
                file.write_bytes(text.encode("utf-8"))
            assert file.read_text(encoding="utf-8")==text
            groups.append({"module":module,"source_sha256":sha256(file.read_bytes()).hexdigest(),"phase":phase,"origin":origin,
                           "parent":[list(map(str,p)) for p in parent],"proofs":proofs,"ordered_leaf_ids":members})
    assert used==set(published["proofs"]) and len(used)==17 and len(seen)==867
    remaining={key for keys in published["remaining"].values() for key in keys}
    assert remaining==set(by_key)-seen and len(remaining)==3208 and len(survivors)==16
    assert set(incoming)-set(survivors)=={"70","74","75"}
    for origin, leaves in survivors.items():
        assert {v["leaf"] for v in leaves}==set(published["remaining"][origin])
        for v in leaves:
            assert origin==origin_of[v["leaf"]] and box(v[k] for k in AXES)==by_key[v["leaf"]]
    result={"scope":"Geometry of closed leaves, completeness of regime selection, signs in the archived receipts and positive pivots in the integer factors. The receipt ceilings remain external numerical data. The physical meanings of all coefficient rows are separate obligations.",
            "inputs":inputs,"groups":groups,"strict_ceilings":len(used),"closed_leaves":len(seen),"remaining_leaves":len(remaining)}
    target=SUITE/"build/colored-box-receipts.json"
    if write:target.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    assert json.loads(target.read_text(encoding="utf-8"))==result
    return result

if __name__=="__main__":
    data=run("--write" in sys.argv)
    print(f"{len(data['groups'])} groups, {data['strict_ceilings']} ceilings, {data['closed_leaves']} closed leaves, {data['remaining_leaves']} remaining.")

