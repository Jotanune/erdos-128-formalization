"""Link the two named control graphs and both real optima to their finite certificates."""
from pathlib import Path
import csv
import json
import re
from fractions import Fraction
from hashlib import sha256
from census import OUT, SP, read, sha

EX = "SparseHalfSuite.SphericalExact."
SPECS = (("Clebsch",5,3,1,512),("Higman_Sims",22,8,2,30000))
DECLS = {"Main_SphericalExactRegular": ("gram_lower","uniform_bill","regular_values"),
         "Main_SphericalExactTables": ("clebsch_table",),
         "Main_SphericalExactHundred": ("higman_sims_table",),
         "Main_SphericalExactExamples": ("of_table","clebsch_exact","higman_sims_exact")}
def verified():
    graph = {r["name"]:r for r in read(SP/"bank.json")}
    halves = {r["name"]:r for r in read(SP/"potential.json")}
    src = SP/"lean/R2_Controls.lean"
    source = src.read_text("utf8")
    outputs = {}
    for idx,(name,d,t,r,b) in enumerate(SPECS):
        row = graph[name]
        n=len(row["units"])
        assert row["units"] == [1]*n
        masks=[0]*n
        for v,w in row["edges"]:
            assert v!=w and not (masks[v]>>w)&1
            masks[v]|=1<<w
            masks[w]|=1<<v
        u,m=re.search(r"def g"+str(idx)+r" : Graph := ⟨#(\[[\d, ]+\]),#(\[[\d, ]+\])⟩",source).groups()
        assert json.loads(u)==row["units"] and json.loads(m)==masks
        rates=halves[name]["doubled_half"]
        assert set(rates)=={0,2} and sum(rates)==n
        side=sum(1<<j for j,val in enumerate(rates) if val)
        assert f"strong g{idx} {side} {d} {t} {r} {b}=true" in source
        K=[[n*((mask>>j&1)+t*(i==j))-(d+t) for j in range(n)] for i,mask in enumerate(masks)]
        for i,mask in enumerate(masks):
            assert mask.bit_count()==d
            assert sum(rates[j]-1 for j in range(n) if mask>>j&1)==-t*(rates[i]-1)
            for j in range(n):
                assert n*n*(r+t)*((mask>>j&1)+t*(i==j))==sum(v[i]*v[j] for v in K)+b
        beta=Fraction(d-t,8*n)
        for lang in ("en","es"):
            with (OUT/"main_paper"/lang/"anc/controls.csv").open(encoding="utf-8-sig",newline="") as f:
                public=next(rec for rec in csv.DictReader(f) if rec["name"]==name)
            assert all(Fraction(public[k])==beta for k in ("exact","qlo4","qhi4")) and Fraction(public["L"])==0
        outputs[name]={"n":n,"ordered_gram_entries":n*n,"d":d,"shift":t,"basis_bias":b,"sign_mask":str(side),
                       "beta":str(beta),"sphereValue":str(4*beta)}
    mods={}
    for mod,suffixes in DECLS.items():
        path=OUT/"lean_suite"/(mod+".lean")
        obj=path.with_suffix(".olean")
        rec=path.parent/"receipts"/(mod+".json")
        d=read(rec)
        assert d["source"]==sha(path) and d["olean"]==sha(obj) and d["threads"]==1 and d["seconds"]<60
        expected={EX+n for n in suffixes}
        assert set(re.findall(r"^#print axioms ([\w.]+)$",path.read_text("utf8"),re.M))==expected
        for dec in expected:
            found=re.search(r"'"+re.escape(dec)+r"' depends on axioms: \[(.*?)\]",d["output"],re.S)
            assert found
            axioms={s.strip() for s in found[1].split(",")}
            trust={"Classical.choice","Quot.sound","propext"}
            if dec in (EX+"higman_sims_table",EX+"higman_sims_exact"):trust.add("Lean.ofReduceBool")
            assert axioms==trust
        mods[mod]={"source":sha(path),"object":sha(obj),"receipt":sha(rec),"endpoints":sorted(expected)}
    return {"graphs":outputs,"modules":mods,"source_sha256":{p.name:sha(p) for p in (SP/"bank.json",SP/"potential.json",src,SP/"r2_controls.py")},
            "ordinary_statements": ["beta", "R4Sphere.sphereValue"],"physical_source":"Original g0/g1 adjacency matrices and unit weights",
            "compiled_evaluation":"The 100 by 100 integer Gram table entails 1,000,000 centered integer products. Its single kernel-only attempt reached the 59 s limit. The compiled finite test is inherited only by the Higman–Sims equality."}
if __name__=="__main__":
    d=verified()
    (OUT/"build/spherical-exact-examples.json").write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n","utf8")
    print(d["graphs"])
