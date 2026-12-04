"""Join the four sources of physical bounds to the exact seventy published rows."""
from fractions import Fraction
from pathlib import Path
import json
import sys
from census import OUT,read,sha
from control_halves_annex import checked as verify_halves
from control_extrema_models import verify as verify_large_models

RECEIPT=OUT/"build/control-table-complete.json"
RECORDS={"ordinary":"control-extrema-ordinary","hundred_site":"control-extrema-models",
         "rational_intervals":"control-intervals-rational","physical_intervals":"control-intervals-physical"}
DECLARATIONS={
    "Main_ControlExtremaBookOrdinary":"SparseHalfSuite.ControlExtrema.fixed_costs",
    "Main_ControlExtremaHundreds":"SparseHalfSuite.ControlExtrema.wagner_hundred",
    "Main_ControlIntervalsComplete":"SparseHalfSuite.ControlIntervals.eight_physical_intervals"}

def verified():
    from control_extrema_fields import verified as verify_ordinary
    from control_intervals_receipt import verify as verify_intervals
    inputs={k:OUT/"build"/(n+".json") for k,n in RECORDS.items()}
    models,ordinary,intervals=verify_large_models(),verify_ordinary(),verify_intervals()
    for k,data in (("ordinary",ordinary),("hundred_site",models),("physical_intervals",intervals)):
        assert data==read(inputs[k]),k
    archive=verify_halves()
    assert (archive["controls"],archive["exact"],archive["intervals"])==(70,62,8)
    rows=read(OUT/"main_paper/en/anc/physical-halves.json")["controls"]
    rational=read(inputs["rational_intervals"])["controls"]
    exact={v["name"]:v["beta"] for v in ordinary["cases"]}
    assert len(exact)==60 and ordinary["pivots"]==920
    assert exact.keys().isdisjoint(models["models"])
    exact.update({k:v["value"] for k,v in models["models"].items()})
    assert len(exact)==62 and len(rational)==8 and exact.keys().isdisjoint(rational)
    assert exact.keys()|rational.keys()=={r["graph"] for r in rows}
    records={}
    for r in rows:
        name=r["graph"]
        if r["status"]=="exact":
            assert name in exact and Fraction(r["lower"])==Fraction(exact[name])==Fraction(r["energy"])
            source="hundred_site" if name in models["models"] else "ordinary"
        else:
            assert r["status"]=="enclosure" and name in rational
            cert=rational[name]
            assert Fraction(cert["physical_lower"])==Fraction(r["lower"])<Fraction(r["energy"])==Fraction(cert["physical_upper"])
            source="physical_intervals"
        records[name]={"lower":r["lower"],"upper":r["energy"],"source":source}
    proofs={}
    for module,decl in DECLARATIONS.items():
        path=OUT/"lean_suite/receipts"/(module+".json")
        d=read(path); src=OUT/"lean_suite"/(module+".lean")
        assert sha(src)==d["source"] and sha(src.with_suffix(".olean"))==d["olean"] and ("'"+decl+"' ") in d["output"]
        proofs[module]=dict(declaration=decl,source=d["source"],object=d["olean"],receipt=sha(path))
    assert "'SparseHalfSuite.ControlExtrema.higman_sims_hundred' " in read(OUT/"lean_suite/receipts/Main_ControlExtremaHundreds.json")["output"]
    return dict(control_count=70,exact_minima=62,enclosures=8,physical_upper_witnesses=70,
               scope="Physical half energies in the original normalized vertex capacities; each undirected edge is counted once.",
               annex_sha256=archive["sha256"],source_receipts={k:sha(p) for k,p in inputs.items()},proofs=proofs,rows=records)

if __name__=="__main__":
    data=verified()
    if "--record" in sys.argv:
        RECEIPT.write_bytes((json.dumps(data,ensure_ascii=False,indent=2)+"\n").encode())
    assert data==read(RECEIPT)
    print("70 physical controls: 62 exact minima, eight two-sided enclosures.",sha(RECEIPT))
