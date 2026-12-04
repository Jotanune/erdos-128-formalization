"""Compile the original IR of the centered checker and test concrete archive rows."""
import json,re,sys
from fractions import Fraction as F
from pathlib import Path
from forest_native_run import run, lean_slot
from forest_native_build import BASE,OUT,CFLAGS,LIBS,digest,wsl,MATHLIB
from forest_joint_panels import joint_events
from forest_joint_packed import encode
from forest_joint_candidate_union import OUT as UNION, inspect_row
TARGET="l_SparseHalfSuite_Cuts_DirectPanels_DegreeTape_vectorTable"
MANIFEST=OUT/"vector-native.json"

def build():
    source=(OUT/"NativeExtract.lean").read_text(encoding="utf-8")
    source=source.replace("Main_ForestPricedTable","Main_ForestVectorTables").replace("DegreeTape.pricedTable","DegreeTape.vectorTable").replace("NativeArchiveIR","VectorArchiveIR")
    (OUT/"VectorExtract.lean").write_bytes(source.encode())
    export="{ global: initialize_VectorArchiveIR; "+TARGET+"; "+TARGET+"___boxed; local: *; };\n"
    (OUT/"vector-exports.map").write_bytes(export.encode())
    r=run("vector-original-ir",["--run","VectorExtract.lean"],53,dependency=True)
    if r["returncode"]:raise RuntimeError(r["output"])
    command=["gcc",*CFLAGS,"VectorArchiveIR.c","-L.","-lArchiveRat",LIBS[0],"-Wl,--version-script=vector-exports.map",*LIBS[1:],"-o","libVectorArchiveIR.so"]
    with lean_slot(dependency=True):wsl(command)
    exports=sorted(s.split()[-1] for s in wsl(["nm","-D","--defined-only","libVectorArchiveIR.so"]).splitlines())
    assert exports==sorted(["initialize_VectorArchiveIR",TARGET,TARGET+"___boxed"])
    symbols=(OUT/"VectorArchiveIR.symbols").read_text().splitlines()
    modules={}
    for mod in sorted({s.split()[0] for s in symbols}):
        f=Path(*mod.split("."))
        if mod.startswith("Main_Forest"):
            src=BASE/"lean_suite"/f.with_suffix(".lean");obj=src.with_suffix(".olean")
        elif mod.startswith("Mathlib."):
            src=MATHLIB/f.with_suffix(".lean");obj=MATHLIB/".lake/build/lib/lean"/f.with_suffix(".olean")
        elif mod.startswith("Batteries."):
            root=MATHLIB/".lake/packages/batteries";src=root/f.with_suffix(".lean");obj=root/".lake/build/lib/lean"/f.with_suffix(".olean")
        else:raise ValueError(mod)
        modules[mod]={"source":digest(src),"olean":digest(obj)}
    generated=(OUT/"VectorArchiveIR.c").read_text(encoding="utf-8")
    assert re.search(r"LEAN_EXPORT [^\n;]+clippedVector\([^\n]*?\) \{",generated)
    assert "SparseHalfSuite.ForestArithmetic.clippedVector" in (OUT/"VectorArchiveIR.symbols").read_text()
    files=["VectorExtract.lean","VectorArchiveIR.c","VectorArchiveIR.symbols","vector-exports.map","libVectorArchiveIR.so"]
    manifest=dict(command=command,symbols=len(symbols),modules=modules,files={n:digest(OUT/n) for n in files},
                  compiler_inputs=digest(OUT/"build-manifest.json"))
    MANIFEST.write_bytes((json.dumps(manifest,indent=2)+"\n").encode())
    print("original compiler IR",len(modules),len(symbols),flush=True)

def test(e):
    index=json.loads(UNION.read_bytes());rel,j,primary,*_=index["events"][str(e)]
    path=BASE/rel
    assert digest(path)==index["sources"][rel]
    raw=json.loads(path.read_bytes()); row=raw.get("rows",[raw])[j]
    box,event=next((b,r) for i,b,r in joint_events() if i==e)
    assert row["event"]==e and row["archive_event_hash"]==primary
    strong="tree" in row
    if strong:
        assert set(row["tree"])=={"leaf"}
        row=row["tree"]["leaf"]
    assert row["axes"]==[0,1,2]
    inspect_row(box,event,row)
    n="VectorCase"+str(e);ns="SparseHalfSuite."+n
    data=encode(row); flag=str(strong).lower()
    src="\n".join(("import Main_ForestVectorTables","namespace "+ns,"open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.DegreeTape",
        'def data : String:="'+data+'"',f"theorem checked : vectorTable {flag} data 1 = true:=by native_decide",
        "theorem certified {rs : List JointRecord} (rd : readJoints data=some rs) {r : JointRecord} (mem : r∈rs)",
        "    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) r.region.box :=",
        "  frozen_table_terminal (by simpa only [vector_table_agrees] using checked) rd mem lo hi","end "+ns,"#print axioms "+ns+".checked","#print axioms "+ns+".certified",""))
    (OUT/(n+".lean")).write_bytes(src.encode())
    flags=["--load-dynlib=./libArchiveRat.so","--load-dynlib=./libVectorArchiveIR.so","--plugin=./libVectorArchiveIR.so","-Dinterpreter.prefer_native=true"]
    rec=run(n,[*flags,"-o",n+".olean",n+".lean"])
    print(n,rec["seconds"],rec["returncode"],rec["output"][-600:],flush=True)
    if rec["returncode"]:raise SystemExit(rec["returncode"])
    proofs=re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]",rec["output"])
    assert [s for s,_ in proofs]==[ns+".checked",ns+".certified"] and all({a.strip() for a in listing.split(",")}=={"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"} for _,listing in proofs)
    receipt=dict(event=e,primary=primary,archive=index["archive"],region=box,coefficients=event["coefficients"],ceilings=event["ceilings"],
        candidate=rel,index=j,strong=strong,table_hash=digest(path),native_manifest=digest(MANIFEST),source=digest(OUT/(n+".lean")),
        olean=digest(OUT/(n+".olean")),log=digest(OUT/(n+".log.json")),seconds=rec["seconds"],declarations=[s for s,_ in proofs])
    (OUT/(n+".receipt.json")).write_bytes((json.dumps(receipt,default=str,indent=2)+"\n").encode())
if __name__=="__main__":
    if sys.argv[1]=="build":build()
    else:test(int(sys.argv[1]))
