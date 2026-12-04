"""Audit the fixed window controls at both their recorded quotas and their actual physical occupancies."""
from collections import Counter
import json
import re
from window_controls_witnesses import ROOT,SP,F,T,LIMIT,load,lines,require,digest,witnesses,render,blocks,energy

PRIMARY={
    "bank.json": "7f5afc72c1836a36701cd49ceacfd73481a75a462cdc062a1eee45f2c1259ec3",
    "search.json": "404e8f53da0ff699eee514159a54487e424f8c336bb7f66adeb98444a3598804",
    "r2_adversary.py": "975f5af42a059b6989a8b9b1938549c380de4548e7f1616f15b55ef5e86a47c5",
    "r2_regimes.jsonl": "26ea89d375ab90480b69708414924e1e403e6814cdfafe39d494ffbdc44d8612",
    "r2_sweep.jsonl": "55fee7cf0dfe3fb7b6d8e75a85547d1a9633cc564e760ce21ea010fb9511ba56",
    "r2_embedding.jsonl": "40989ff2a123404cb4b33149ddc81c37f486e2ee0c2e4edc85aec2be2fe9031a",
    "r3_window.json": "83a37b8517643a71ff5fa78584c4a752779b3840ecf8310f525579d919dd78bf",
    "r3_anatomy.json": "6bab4b5606d802c495e3e7defed9a885abb241a0755f37be4a9992db44a74673",
    "r3_scale_exact.json": "f3939d440ddeb5cfcd0b97167aa6f233447acd51fab4ef1b71a0539b305db513",
    "r4_repair_cert.json": "a401f84660dd6e5368023b7c1ed833790526a876dadf8b11c7321e2f31f1e0c9",
    "r3_delivery.json": "5a888f56adf1117dccb20159d9b5245d23c8b9b2414ff40f4220a1863fc869ab",
    "r4_delivery.json": "5264cf903196127e9d17a3027318d42be2d9b5f9a5c11da4cb552e12d16c10f9",
    "lean/R3_Window.lean": "d30f4e8b8bd100db772e2a0de5948658de3cbf06d27904a0f0f25fda8a3c1eea",
    "lean/R3_WindowCheck.lean": "3abd272e6a7a0081635f99e0495460a1112001ac98a95e81e107b0dc3df541d8",
    "lean/R3_GluingHalfCross.lean": "62c5975d41575bc1f9352b35897acbb7b70a26524f07a3fcae4fe5d030a04f75",
    "lean/R3_VariationalBarrier.lean": "c36b99b9e0560c0028fa7e5ce194496c52b2ab9e694236873a73a43886532e9a",
    "lean/R4_RepairedBarrier.lean": "a76fb808664ec4351ec7c18f452a4d1d5d9ccb76b27f722def6b0e24b1ba8982",
    "lean/R4_RepairedCheck.lean": "d8961c63379aa9755793c0d12183f62718a29870da889f7b973ad3c7ab3d6527"
}
STANDARD={"propext","Quot.sound","Classical.choice"}
SCOPE="SparseHalfSuite.CriticalControls."
GENERAL=["Bridge","Paired","Complete","Subsets","Uniform","Nine","FixedOptimum"]

def expected_axioms():
    return {},set()

def module(name):
    directory=ROOT/"lean_suite"
    p=directory/(name+".lean");rp=directory/"receipts"/(name+".json")
    r=json.loads(rp.read_bytes());text=p.read_text("utf8")
    require(r["source"]==digest(p) and r["olean"]==digest(p.with_suffix(".olean")),name)
    imports=re.findall(r"^import ([\w.]+)$",text,re.M)
    local={k:digest(directory/(k+".olean")) for k in imports if (directory/(k+".lean")).is_file()}
    require(r["local_import_sha256"]==local and r["threads"]==1 and 0<r["seconds"]<r["timeout_seconds"]<=60,name+" imports")
    deps={}
    for decl,a in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",r["output"],re.S):
        used={k.strip() for k in a.replace("\n"," ").split(",")}
        sites,consequences=expected_axioms()
        extra=used-STANDARD
        required={"Lean.ofReduceBool"} if decl in set(sites.values())|consequences else set()
        require(extra==required,decl+" trust")
        deps[decl]=sorted(used)
    for d in re.findall(r"'([^']+)' does not depend on any axioms",r["output"]):deps[d]=[]
    require(set(deps)==set(re.findall(r"^#print axioms ([\w.]+)$",text,re.M)) and deps,name+" declarations")
    return dict(source=r["source"],object=r["olean"],receipt=digest(rp),seconds=r["seconds"],imports=local,declarations=deps)

def verify():
    for path,sha in PRIMARY.items():require(digest(SP/path)==sha,path)
    # The protected historical census binds the imported core objects and source files.
    census=json.loads((ROOT/"build/source-census.json").read_bytes())["lean"]
    historical={}
    for k in ("R3_Window","R3_WindowCheck","R3_GluingHalfCross","R3_VariationalBarrier","R4_RepairedBarrier","R4_RepairedCheck"):
        src=SP/"lean"/(k+".lean");m=census[k];rec=src.with_suffix(".receipt.json")
        require(m["source"]==digest(src) and m["olean"]==digest(src.with_suffix(".olean")) and m["receipt"]==digest(rec),k)
        historical[k]=dict(source=m["source"],object=m["olean"],receipt=m["receipt"],compiled=m["native"])
    cases=witnesses();groups=list(blocks(cases))
    for group in groups:
        n=f'Main_WindowControlsGroup{group[0]["index"]:02d}'
        require((ROOT/"lean_suite"/(n+".lean")).read_text('utf8')==render(group),n+" actual witness data")
    names=["Main_WindowControls"+s for s in GENERAL]+[f'Main_WindowControlsGroup{group[0]["index"]:02d}' for group in groups]
    verified={n:module(n) for n in names}
    counts=Counter(r["kind"] for r in cases)
    small=Counter(r["kind"] for r in cases if r["bound"]<=F(1,50))
    require(counts=={"scale":16,"shore":25,"half-cross":1} and small=={"scale":8,"shore":23},"method counts")
    require(len(cases)==42 and sum(small.values())==31 and max(r["bound"] for r in cases)==F(load("r3_delivery.json")["window"]["maximum"]),"reported thresholds")
    q=load("r4_repair_cert.json");ra=load("r3_anatomy.json");rr=q["row"];ar=ra["row"]
    require(rr["edges"]==ar["edges"] and rr["units"]!=ar["units"],"perturbation")
    qf=[F(x,2*sum(rr["units"])) for x in q["x"]];w=[F(v,sum(rr["units"])) for v in rr["units"]]
    require(sum(qf)==F(1,2) and all(0<=a<=v for a,v in zip(qf,w)) and energy(rr["edges"],qf)==F(q["free"])==F(1224,82369),"perturbed physical quota")
    fixed=next(r for r in cases if r["kind"]=="half-cross")
    uniform=next(r for r in lines("r2_embedding.jsonl") if r["name"]==fixed["name"])
    fixedrates=load("r3_scale_exact.json")["interval"]
    require(fixed["cost"]==F(16,729) and uniform["exact"][0]=="5/324" and min(map(F,fixedrates))>LIMIT and q["shore"]=="4306971/164738000","two topologies/budgets")
    return dict(result="verified",theorem=SCOPE+"fixed_control_census",source_bank=70,
        density_closed_interval=["2486/10000","3197/10000"],strict_threshold="3/125",strict_count=42,
        small_threshold="1/50",small_budget_count=31,method_counts=dict(counts),small_budget_methods=dict(small),
        threshold_scope="The count 31 concerns the published certificate budgets. A larger budget gives no lower bound for beta.",
        primary_sha256=PRIMARY,historical=historical,modules=verified,
        fixed_uniform=dict(name=fixed["name"],density=str(fixed["density"]),old_scale_minimum=fixedrates,old_best_shore="3/98",
            original_ten_site_budget="12389/364500",corrected_ten_site_budget="8639/364500",actual_ten_site_cost="16/729",
            exact_beta="5/324",exact_theorem=SCOPE+"fixed_exact"),
        perturbed=dict(same_edges=True,distinct_weights=True,included_among_42=False,density=str(2*energy(rr["edges"],w)),
            old_best_shore="4484721/164738000",corrected_best_shore=q["shore"],free_physical_cost=q["free"],
            historical_complete_comparator="R4Repaired.barrier",free_quota_theorem=SCOPE+"changed_physical"),
        cases=[dict(index=r["index"],source_row=f'R3WindowData.row{r["index"]}',name=r["name"],density=str(r["density"]),
            mode=r["kind"],published_budget=str(r["bound"]),actual_energy=str(r["cost"]),complement=r["comp"],
            physical_occupancies=list(map(str,r["f"])),residual_occupancies=list(map(str,r["r"])),geometry=r["levels"]) for r in cases],
        assumptions="Each displayed finite bound is witnessed directly by a real physical half. For every nonempty residual a concrete half attains the cost required by 49/2000.",
        compiled_decisions_in_physical_theorems=[],compiled_uniform_minimum_check=expected_axioms()[0],
        compiled_uniform_minimum_consequences=sorted(expected_axioms()[1]),external_mathematical_hypotheses=[])

if __name__=="__main__":
    result=verify()
    (ROOT/"build/window-controls-physical.json").write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n","utf8",newline="\n")
    print("42 certified fixed graphs; 31 published budgets at most 1/50")
