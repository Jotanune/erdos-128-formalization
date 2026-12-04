"""Emit independently checkable cell proofs and combine them into one physical terminal."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
from forest_joint_panels import BASE,joint_events
from forest_joint_tables import const,rat,rule

FOLDER=BASE/"build/forest-joint-correlated"

def specification(row):
    prefix=f"Main_ForestCorrelated{row['event']:06d}"
    ns=f"SparseHalfSuite.Correlated{row['event']:06d}"
    fixed=str(row["fixed"]).lower()
    method="(.centered ["+",".join(map(str,row["axes"]))+"])"
    common=prefix+"Data"
    imports="open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape"
    def source(imports_list,body,printed):
        return "\n".join([*("import "+s for s in imports_list),imports,"namespace "+ns,*body,"end "+ns,
                          *("#print axioms "+ns+"."+s for s in printed),""])
    panel=row["energy"]
    lines=["def region : OuterRecord:="+const(v for pair in row["region"] for v in pair),
           "def bills : PanelParameters:=⟨"+const(panel["base"])+","+ ",".join(map(rat,panel["other"]))+"⟩",
           "def left : Multipliers:="+const(row["coefficients"][0]),"def right : Multipliers:="+const(row["coefficients"][1])]
    cells=[];proofs=[]
    for grid,obs,side in zip(row["grids"],("residual","absolute"),("left","right")):
        previous="0";names=[]
        for k,(end,p,a,b) in enumerate(grid):
            label=side+f"{k:02}";names.append(label)
            lines.append("def "+label+" : Slab:=⟨"+rat(end)+",."+p+","+rule(a)+","+rule(b)+"⟩")
            equation="rawSlabCheck "+label+" "+method+" region "+side+" ."+obs+" bills.base.J bills.base.bias "+fixed+" "+previous
            cells.append((prefix+label.capitalize(),label+"_ok",equation))
            previous=label+".endAt"
        lines.append("def "+side+"Slabs : List Slab:=["+",".join(names)+"]")
        proofs.append("theorem "+side+"_grid : rawGrid "+method+" region "+side+" ."+obs+
            " bills.base.J bills.base.bias "+fixed+" "+side+"Slabs=true:=by\n  "+
            "simp only [rawGrid,"+side+"Slabs,walkSlabs,"+",".join(k+"_ok" for k in names)+",Bool.and_true]\n  decide +kernel")
    lines += ["theorem charges : MultipliersCheck left=true ∧ MultipliersCheck right=true:=by decide +kernel"]
    yield common,source(["Main_ForestCenteredTerminal"],lines,["charges"])
    for mod,decl,eq in cells:
        yield mod,source([common],["theorem "+decl+" : "+eq+"=true:=by native_decide"],[decl])
    final=prefix+"Complete"
    proof=proofs+["theorem verified : rawTerminal "+method+" region bills left right "+fixed+" leftSlabs rightSlabs "+str(panel["n"])+"=true:=by",
        "  simp only [rawTerminal,left_grid,right_grid,charges.1,charges.2,Bool.and_true,Bool.true_and]",
        "  decide +kernel", "theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):JointBox (T:ℝ) region.box:=",
        "  raw_terminal_sound "+method+" region bills left right "+fixed+" leftSlabs rightSlabs "+str(panel["n"])+" verified lo hi"]
    yield final,source([mod for mod,_,_ in cells],proof,["left_grid","right_grid","verified","terminal"])

def validate(modules):
    from forest_joint_panels import PACKAGE
    known_semantics=json.loads((BASE/"build/forest-joint-scan.json").read_bytes())
    passed=set(known_semantics["passed_events"])
    wanted={r.stem for r in (BASE/"lean_suite").glob("Main_ForestCorrelated*Complete.lean")}
    certified={}
    for path in FOLDER.glob("*.json"):
        row=json.loads(path.read_bytes())
        outputs=list(specification(row))
        if outputs[-1][0] not in wanted:continue
        for name,src in outputs:
            assert name in modules and modules[name]["source"]==sha256(src.encode()).hexdigest()
        assert outputs[-1][0] in modules
        assert f"SparseHalfSuite.Correlated{int(row['event']):06d}.terminal" in modules[outputs[-1][0]]["declarations"]
        event=row["event"]
        assert event not in passed and event not in certified and str(event)==path.stem
        certified[event]=row
        wanted.remove(outputs[-1][0])
    assert not wanted
    if certified:
        from forest_direct_subdivision import residual
        remaining={e for e,tag,_ in residual() if tag=="momentos_conjuntos"}
        assert certified.keys()<=remaining
        found=set()
        for e,box,event in joint_events():
            if e not in certified:continue
            r=certified[e]
            assert sha256(json.dumps(event,sort_keys=True).encode()).hexdigest()==r["archive_event_hash"]
            assert tuple(tuple(map(F,ab)) for ab in r["region"])==box and r["coefficients"]==event["coefficients"]
            assert r["fixed"]==event.get("upper_price",False)
            assert [F(r["energy"]["base"][i]) for i in (5,14)]==list(map(F,event["ceilings"]))
            found.add(e)
        assert found==certified.keys()
    return dict(leaves=len(certified),boxes=len(certified),events=sorted(certified),
                degree_intervals=sum(len(s) for r in certified.values() for s in r["grids"]),
                energy_intervals=sum(r["energy"]["n"] for r in certified.values()))

def expected_axioms():
    site={};derived=set()
    for path in FOLDER.glob("*.json"):
        r=json.loads(path.read_bytes());ns=f"SparseHalfSuite.Correlated{r['event']:06d}."
        for name,src in specification(r):
            if not (BASE/"lean_suite"/(name+".lean")).is_file():continue
            if name.endswith("Complete"):
                derived.update(ns+key for key in ("left_grid","right_grid","verified","terminal"))
            elif not name.endswith("Data"):
                import re
                match=re.search(r"^theorem (\w+) ",src,re.M);assert match
                site[name]=ns+match.group(1)
    return site,derived

def generate(event,limit):
    row=json.loads((FOLDER/f"{event}.json").read_bytes());assert row["event"]==event
    for j,(m,s) in enumerate(specification(row)):
        if limit is not None and j>=limit:break
        path=BASE/"lean_suite"/(m+".lean")
        if not path.exists() or path.read_bytes()!=s.encode():path.write_bytes(s.encode())

if __name__=="__main__":
    import sys
    generate(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else None)
