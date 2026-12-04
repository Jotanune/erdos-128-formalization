"""Audit the archived Gram factors, realised halves, regenerated Lean tables and all object receipts."""
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from control_intervals_data import LEAN,NS,P,data,group,val
from control_intervals_witnesses import audit,banks,ROOT,SP,NAMES,require,digest

BASE=("Gram","Packed","Data","Physical")
def summary(Id,n,segments):
    ns=NS+".Case"+Id
    imports="".join(f"import {P}Rows{Id}x{a:03d}\n" for a,_,_ in segments)
    g=f"import {P}Physical\n"+imports+f"namespace {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
    header_engine="native_decide" if n>=625 else "decide +kernel"
    g+=f"theorem header : totalTest book=true := by {header_engine}\n"
    g+="theorem rows : Rows book := by\n  intro i\n  have cap := i.isLt\n"
    for j,(a,b,_) in enumerate(segments):
        end=a+b
        if j+1<len(segments):
            g+=f"  by_cases h{j} : i.val < {end}\n  · exact in_span rows{a:03d} i (by omega) (by omega)\n"
        else:g+=f"  exact in_span rows{a:03d} i (by omega) (by omega)\n"
    g+="theorem physical_interval : let w:=amounts book.u book.N; let f:=amounts book.f book.D\n"
    g+="    f∈halves w ∧ energy (matrix book) f=(book.high:ℝ) ∧ (book.low:ℝ)≤beta (matrix book) w ∧ beta (matrix book) w≤(book.high:ℝ) := interval rows header\n"
    for decl in ("header","rows","physical_interval"):g+=f"#print axioms {ns}.{decl}\n"
    return g+f"end {ns}\n"

def complete(rational):
    imports="".join(f"import {P}Case{i:02d}\n" for i in range(len(NAMES)))
    source=imports+f"namespace {NS}\nnoncomputable section\n"
    source+="def PhysicalInterval {n} (d : Book n) (low high : ℚ) : Prop :=\n"
    source+="  let w:=amounts d.u d.N\n  let f:=amounts d.f d.D\n  f∈halves w ∧ energy (matrix d) f=(high:ℝ) ∧ (low:ℝ)≤beta (matrix d) w ∧ beta (matrix d) w≤(high:ℝ)\n"
    props=[];proof=[]
    for i,name in enumerate(NAMES):
        r=rational["controls"][name]
        props.append(f"PhysicalInterval Case{i:02d}.book {val(r['physical_lower'])} {val(r['physical_upper'])}")
        proof.append(f"Case{i:02d}.physical_interval")
    return source+"theorem eight_physical_intervals :\n    "+" ∧\n    ".join(props)+" :=\n  ⟨"+",".join(proof)+"⟩\nend\n#print axioms "+NS+".eight_physical_intervals\nend "+NS+"\n"

def ranges():
    plan=json.loads((ROOT/"build/control-intervals-plan.json").read_bytes())
    require(set(plan)==set(NAMES),"all physical models")
    for nm in NAMES:
        j=0
        for start,count,compiled in plan[nm]:
            require(start==j and count>0 and isinstance(compiled,bool),"ordered disjoint row ranges")
            j+=count
    return plan

def expected_axioms(plan=None):
    if plan is None:plan=ranges()
    sites={};consequences=set()
    for i,name in enumerate(NAMES):
        Id=f"{i:02d}";has_native=False
        for a,b,native in plan[name]:
            if native:
                sites[P+f"Rows{Id}x{a:03d}"]={NS+f".Case{Id}.rows{a:03d}"};has_native=True
        if has_native:
            sites[P+"Case"+Id]={NS+f".Case{Id}.header"}
            consequences|={NS+f".Case{Id}."+d for d in ("rows","physical_interval")}
    if sites:consequences.add(NS+'.eight_physical_intervals')
    return sites,consequences

def verify():
    rational=audit()
    require(rational==json.loads((ROOT/"build/control-intervals-rational.json").read_bytes()),"rational replay")
    plan=ranges();site,cons=expected_axioms(plan)
    graphs={g["name"]:g for g in banks()};modules=[P+s for s in BASE];decs={}
    with zipfile.ZipFile(SP/"r2_gram_witnesses.zip") as z:
        for i,name in enumerate(NAMES):
            Id=f"{i:02d}";ns=NS+".Case"+Id;r=rational["controls"][name];g=graphs[name];spans=plan[name]
            require(sum(b for _,b,_ in spans)==len(g["units"]),"all rows")
            with np.load(io.BytesIO(z.read(r["graph_id"])),allow_pickle=False) as ar:
                module=P+"Graph"+Id;modules.append(module)
                require((LEAN/(module+".lean")).read_text("utf8")==data(name,Id,g,r,ar["H"]),"immutable graph and Gram encoding")
            for a,b,native in spans:
                module=P+f"Rows{Id}x{a:03d}";modules.append(module)
                require((LEAN/(module+".lean")).read_text("utf8")==group(Id,a,b,native),"row proof")
            module=P+"Case"+Id;modules.append(module)
            require((LEAN/(module+".lean")).read_text("utf8")==summary(Id,len(g["units"]),spans),"physical endpoint pair")
            decs[name]=ns+".physical_interval"
    allmod=P+'Complete';modules.append(allmod)
    require((LEAN/(allmod+'.lean')).read_text('utf8')==complete(rational),'all eight endpoints')
    receipts={}
    for m in modules:
        rec=json.loads((LEAN/"receipts"/(m+".json")).read_bytes())
        src=(LEAN/(m+".lean")).read_text("utf8")
        deps={d:digest(LEAN/(d+".olean")) for d in re.findall(r"^import ([\w.]+)$",src,re.M) if (LEAN/(d+".lean")).is_file()}
        require(rec["module"]==m and rec["source"]==digest(LEAN/(m+".lean")) and rec["olean"]==digest(LEAN/(m+".olean"))
            and deps==rec["local_import_sha256"] and rec["threads"]==1 and 0<rec["seconds"]<rec["timeout_seconds"]<=60
            and "version 4.21.0," in rec["version"],"objects and direct dependencies")
        rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",rec["output"])
        require(bool(rows) and "sorryAx" not in rec["output"],"axiom receipt")
        for d,ax in rows:
            axioms={x.strip() for x in ax.split(",") if x.strip()}
            require(axioms<={"propext","Quot.sound","Classical.choice","Lean.ofReduceBool"} and
                (("Lean.ofReduceBool" in axioms)==(d in site.get(m,set()) or d in cons)),"exact axiom set")
        receipts[m]=rec
    return dict(result="eight physical intervals",models=decs,rational_proof=rational,
                rows=sum(len(graphs[n]["units"]) for n in NAMES),
                ordered_matrix_entries=sum(len(graphs[n]["units"])**2 for n in NAMES),
                numerical_blocks=plan,modules=receipts,
                compiled_sites={k:sorted(v) for k,v in site.items()},compiled_consequences=sorted(cons),
                external_mathematical_hypotheses=[])

if __name__=="__main__":
    r=verify()
    (ROOT/"build/control-intervals-physical.json").write_text(json.dumps(r,indent=2)+"\n",encoding="utf8")
    print("Both physical endpoints verified in Lean for eight control graphs.")
