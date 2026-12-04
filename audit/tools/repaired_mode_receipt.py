"""Link the published one-mode counterexample to its physical Lean conclusions."""
import json
import re
import sys
from fractions import Fraction
from census import OUT, SP, read, sha
from repaired_mode_data import code
from repaired_shore_check import checked as shore_check, MODULES as SHORE

TERMINAL="Main_RepairedPhysicalConclusion"
NS="SparseHalfSuite.RepairedPhysical."
CERT=OUT/"build/repaired-mode-physical.json"
BLOCK=["Main_RepairedModeData","Main_RepairedModeNumeric","Main_RepairedSimple","Main_RepairedModePhysical",
       "Main_RepairedTwin","Main_RepairedScale",*["Main_RepairedCover"+c for c in "ABCDEF"],
       "Main_RepairedCoverNumeric","Main_RepairedAllScales","Main_RepairedOrientation",*SHORE,TERMINAL]

def checked(modules=None):
    base=OUT/"lean_suite"
    assert (base/"Main_RepairedModeData.lean").read_bytes()==code().encode()
    original=read(SP/"r4_repair_cert.json")
    archived=read(SP/"r4_delivery.json")
    assert archived["artifacts"]["r4_repair_cert.json"]==sha(SP/"r4_repair_cert.json")
    center=shore_check(modules)
    assert center["levels"]==17 and center["admissible_pairs"]==18
    assert Fraction(original["shore"])==Fraction(4306971,164738000)>Fraction(49,2000)
    assert Fraction(original["free"])==Fraction(1224,82369)<Fraction(1,50)
    assert set(BLOCK)=={p.stem for p in base.glob("Main_Repaired*.lean")}
    graph=original["row"]
    units=graph["units"]
    N=sum(units)
    edges=graph["edges"]
    degrees=[Fraction(sum(units[j] if i==v else units[i] if j==v else 0 for i,j in edges),N) for v in range(len(units))]
    rho=2*sum(Fraction(units[i]*units[j],N*N) for i,j in edges)
    assert (len(units),N,len(edges),rho,min(degrees),max(degrees))==(18,574,48,Fraction(1191,4018),Fraction(64,287),Fraction(193,574))
    pins={}
    for n in BLOCK:
        src=base/(n+".lean"); obj=src.with_suffix(".olean"); rec=base/"receipts"/(n+".json")
        d=read(rec); text=src.read_text("utf8")
        assert sha(src)==d["source"] and sha(obj)==d["olean"] and d["threads"]==1 and 0<d["seconds"]<d["timeout_seconds"]<=60,n
        for imp,h in d["local_import_sha256"].items():assert sha(base/(imp+".olean"))==h,(n,imp)
        names=re.findall(r"^#print axioms ([\w.]+)$",text,re.M)
        assert names and all("'"+q+"' " in d["output"] for q in names)
        assert "Lean.ofReduceBool" not in d["output"] and "sorryAx" not in d["output"],n
        pins[n]=dict(source=sha(src),object=sha(obj),receipt=sha(rec),declarations=names)
        if modules is not None:
            v=modules[n]
            assert (v["source"],v["olean"],v["receipt_sha256"],v["declarations"])==(sha(src),sha(obj),sha(rec),sorted(names))
    assert {NS+"least_mode_obstruction",NS+"physical_obstruction"} <= set(pins[TERMINAL]["declarations"])
    return dict(graph=graph["name"],density=str(rho),degree_range=[str(min(degrees)),str(max(degrees))],
                modal_budget=original["shore"],old_shore_minimum="4484721/164738000",physical_half=original["free"],
                quantifiers="Every nonzero least direction, all real scales, all nonempty admissible level sets, either sign and every real residual price.",
                dyadic_cells=[["0","1/4"],["1/4","1/2"],["1/2","1"],["1","2"],["2","4"],["4","8"]],
                source=sha(SP/"r4_repair_cert.json"),delivery=sha(SP/"r4_delivery.json"),modules=pins,shore= center,
                conclusions=[NS+"least_mode_obstruction",NS+"physical_obstruction"])

if __name__=="__main__":
    d=checked()
    if "--record" in sys.argv:CERT.write_bytes((json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode())
    assert d==read(CERT)
    print(d["modal_budget"],d["physical_half"],len(d["modules"]),sha(CERT))
