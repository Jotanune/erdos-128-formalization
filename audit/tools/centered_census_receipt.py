"""Verify the finite centered elliptope theorem and its exact underlying data."""
import json
import math
import re
import sys
from pathlib import Path
from census import OUT, SP, read, sha
from centered_census_tables import BOOK, emit, groupings, rows
from census_physical import CENTER_FILES
PREFIX="SparseHalfSuite.CenteredCensus."
FINAL="Main_CenteredCensusBook"
STANDARD=("Value","PSD","Data","Physical","Price")
HUNDRED=("Main_CenteredCensusHundred","Main_CenteredCensusSigned")
END=("bank_checked","population","bank_strict","bank_degree_band","enlarged_maximum")
RECEIPT=OUT/"build/centered-census-complete.json"

def rendered():
    tab=read(BOOK);m=len(tab)
    assert m==17 and [r["index"] for r in tab]==list(range(m))
    imp=["import "+r["name"] for r in tab]
    books="!["+",".join(r["scope"]+".book" for r in tab)+"]"
    sizes="!["+",".join(str(r["count"]) for r in tab)+"]"
    cases=["  · simpa only [Bool.and_eq_true,beq_iff_eq] using "+r["scope"]+".accepted" for r in tab]
    return "\n".join(imp+["import Main_CenteredCensusPrice","import Main_CenteredCensusHundred", 
        "open Finset R3Spectral","namespace SparseHalfSuite.CenteredCensus","open ReplayBounds FiniteCheck Regular","noncomputable section",
        f"def bank : Fin {m} → Array Witness := "+books, f"def batchSize : Fin {m} → Nat := "+sizes,
        f"theorem bank_checked (b : Fin {m}) : (bank b).size=batchSize b ∧ (bank b).all (fun c=>decide (IntegerChecks c))=true := by",
        "  fin_cases b"]+cases+[
        f"theorem population : (∑ b:Fin {m},(bank b).size)=1703 := by",
        "  simp_rw [fun b=>(bank_checked b).1];decide +kernel",
        f"abbrev Case := Σ b : Fin {m},Fin (bank b).size",
        "def recordAt (x:Case) : Witness := (bank x.1)[x.2.val]",
        "def physicalValue (c:Witness) : ℝ := centeredValue (fullAdj c.graph) (Census.weight c.graph)",
        "theorem bank_strict (x:Case) : physicalValue (recordAt x)<7/100 :=",
        "  physical_bound _ (of_decide_eq_true (Array.all_eq_true.mp (bank_checked x.1).2 x.2.val x.2.isLt))",
        "theorem bank_degree_band (x:Case) (i:Sites (recordAt x)) :",
        "    2/25≤row (fullAdj (recordAt x).graph) (Census.weight (recordAt x).graph) i ∧",
        "    row (fullAdj (recordAt x).graph) (Census.weight (recordAt x).graph) i≤919/2500 :=",
        "  physical_degree_band _ (of_decide_eq_true (Array.all_eq_true.mp (bank_checked x.1).2 x.2.val x.2.isLt)) i",
        "theorem enlarged_maximum :",
        "    IsGreatest (insert (centeredValue (realMatrix (SphericalExact.adj R2Controls.g1 (n:=100)))",
        "        (uniform (Fin 100))) (Set.range (fun x:Case=>physicalValue (recordAt x)))) (7/100) := by",
        "  rw [higman_sims_centered];refine ⟨Set.mem_insert _ _,?_⟩",
        "  rintro a (rfl|⟨x,rfl⟩)","  · exact le_rfl","  · exact (bank_strict x).le",
        "end","end SparseHalfSuite.CenteredCensus"]+["#print axioms "+PREFIX+n for n in END]+[""])

def expected_axioms():
    stem=OUT/"lean_suite"
    sites={}
    consequences=set()
    for r in read(BOOK):
        if (stem/"receipts"/(r["name"]+".json")).is_file():sites[r["name"]]=r["scope"]+".accepted"
    for mod,identifier in (("Main_CenteredCensusSigned","higman_sims_trial"),("Main_CenteredCensusHundred","higman_sims_centered")):
        if (stem/"receipts"/(mod+".json")).is_file():consequences.add(PREFIX+identifier)
    if (stem/"receipts"/(FINAL+".json")).is_file():consequences.update(PREFIX+x for x in END)
    return sites,consequences

def verified():
    primary={n:sha(SP/n) for n in CENTER_FILES}
    archived=read(SP/"r4_delivery.json")
    assert all(archived["artifacts"][k]==h for k,h in primary.items())
    data=emit(write=False)
    bank,_=rows()
    primitive=set()
    for t in bank.values():
        u=t["row"]["units"];scale=math.gcd(*u)
        primitive.add((tuple(x//scale for x in u),tuple(sorted(map(tuple,t["row"]["edges"])))))
    assert len(primitive)==1703
    assert all(len(b["rows"])==b["count"] for b in data)
    assert len({k for b in data for k in b["rows"]})==sum(b["count"] for b in data)==1703
    assert (OUT/"lean_suite"/(FINAL+".lean")).read_bytes()==rendered().encode()
    sites,depend=expected_axioms()
    assert len(sites)==len(data) and {PREFIX+x for x in END} <=depend
    names=["Main_CenteredCensus"+s for s in STANDARD]+list(HUNDRED)+list(sites)+[FINAL]
    closure={}
    for name in names:
        stem=OUT/"lean_suite";src=stem/(name+".lean");obj=src.with_suffix(".olean");pin=stem/"receipts"/(name+".json")
        d=read(pin)
        assert sha(src)==d["source"] and sha(obj)==d["olean"] and d["threads"]==1 and 0<d["seconds"]<d["timeout_seconds"]<=60
        assert "version 4.21.0," in d["version"] and not re.search(r"\b(?:sorry|admit|axiom|unsafe|implemented_by)\b",src.read_text(encoding="utf-8"))
        declarations={q:{t.strip() for t in (a or "").split(",") if t.strip()} for q,a in re.findall(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",d["output"],re.S)}
        assert set(declarations)==set(re.findall(r"^#print axioms ([\w.]+)$",src.read_text(encoding="utf-8"),re.M))
        assert all(ax<={"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"} and
                   ("Lean.ofReduceBool" in ax)==(q in set(sites.values())|depend) for q,ax in declarations.items())
        for dep,h in d["local_import_sha256"].items(): assert sha(stem/(dep+".olean"))==h
        closure[name]=dict(source=sha(src),olean=sha(obj),receipt=sha(pin),seconds=d["seconds"],declarations=sorted(declarations))
    assert closure[FINAL]["declarations"]==sorted(PREFIX+x for x in END)
    return dict(raw_proposals=1731,distinct=1703,distinct_labelled_normalized=len(primitive),heavy_perturbations=12,other_reduced_faces=1691,
                table_count=len(data),tables_sha256=sha(BOOK),primary_source_hashes=primary,
                sdp="centered",strict_threshold="7/100",augmented_uniform_control="Higman–Sims",
                maximum="7/100",maximum_theorem=PREFIX+"enlarged_maximum",face_theorem=PREFIX+"physical_face",
                price_theorem=PREFIX+"physical_price",trust="Numerical table acceptance and the terminal witness inherit compiled Lean evaluation. The general PSD, physical price, degree-band and centering implications use only standard foundations.",
                modules=closure)

def release(modules):
    result=verified()
    assert result==read(RECEIPT)
    for n,pin in result["modules"].items():
        actual=modules[n]
        assert (actual["source"],actual["olean"],actual["receipt_sha256"],actual["declarations"])==(pin["source"],pin["olean"],pin["receipt"],pin["declarations"])
    return result

if __name__=="__main__":
    if sys.argv[1:]==["emit"]:
        (OUT/"lean_suite"/(FINAL+".lean")).write_bytes(rendered().encode())
    else:
        d=verified()
        if sys.argv[1:]==["receipt"]:RECEIPT.write_bytes((json.dumps(d,indent=2,ensure_ascii=False)+"\n").encode())
        else: assert sys.argv[1:]==["verify"] and read(RECEIPT)==d
        print("verified 1703 strict centered bounds and augmented maximum 7/100",sha(RECEIPT))
