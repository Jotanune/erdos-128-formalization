"""Replay both exact coefficient transforms and check the types and imports of the density proofs."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean_suite"
ARCHIVED = "3e73b5741dc9b469bba8877bf7225a00141f4b8a36cb39458f8979f7406fb4c8"
PROOF_TYPES = "de2f3cd48fbedcf1d185d24a6f099c6ad61899567cadd3f5f077de69b2b3cfff"
PREFIX = "SparseHalfSuite.DensityWindow."
ENDPOINTS = [PREFIX+"density_thirteen_fiftieths", PREFIX+"density_seven_twenty_fifths"]
SHARED = "(A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) "
TYPES = [
    SHARED+"(low : DensityCut (Set.Iio (2486/10000)) (1/25)) (density : 2*energy A w≤13/50) : beta A w<23/1000",
    SHARED+"(density : 2*energy A w≤7/25) (cut : ∃ S : Finset I,insideCost A w S≤1/25) : beta A w<23/1000",
]
MODULES = [
    "Bernstein", *["BernsteinBox"+str(i) for i in range(8)], "BernsteinNumerators", "BernsteinWindows",
    *["Fusion"+name for name in ("Average","Cut","CutDilution","Limit","Merge","Pack","Peel")],
    "Matching","PartitionLimit","UniformPartner",
    *["Purchases"+name for name in ("Covariance","Eliminate","Energy","Join","Occupancy","Permutation",
        "Physical","Quota","Trace","Window","WindowScalar")], "WindowComplete"
]
STANDARD = {"propext","Classical.choice","Quot.sound"}

def require(test, message):
    if not test:
        raise ValueError(message)

def hash_file(path):
    return sha256(path.read_bytes()).hexdigest()

def module_proofs(names):
    types, records = {}, {}
    for name in names:
        source = LEAN/(name+".lean")
        obj = source.with_suffix(".olean")
        receipt = LEAN/"receipts"/(name+".json")
        r = json.loads(receipt.read_bytes())
        require(r["source"]==hash_file(source) and r["olean"]==hash_file(obj), name+" stale build")
        require(r["module"]==name and "version 4.21.0," in r["version"] and r["threads"]==1 and
                0<r["seconds"]<r["timeout_seconds"]<=60, name+" compiler")
        s = source.read_text("utf8")
        imports = {j:hash_file(LEAN/(j+".olean")) for j in re.findall(r"^import ([\w.]+)$",s,re.M)
                   if (LEAN/(j+".lean")).is_file()}
        require(imports==r["local_import_sha256"], name+" imports")
        decls = re.findall(r"^#print axioms ([\w.]+)$",s,re.M)
        outputs = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",r["output"])
        private_prefix=r"^_private\."+re.escape(name)+r"\.\d+\."
        printed=[re.sub(private_prefix,"",p) for p,_ in outputs]
        require(decls and printed==decls,name+" declaration list")
        private_names={q for q,(raw,_) in zip(decls,outputs) if re.match(private_prefix,raw)}
        private_types={}
        require(all(set(axioms.split(", "))- {""} <= STANDARD for _,axioms in outputs), name+" axioms")
        for q in decls:
            short = q.rsplit(".",1)[-1]
            prefix="private " if q in private_names else ""
            m = re.search("^"+prefix+r"(?:theorem|lemma) "+re.escape(short)+r"(?=\W)(.*?)\s*:=\s*by\b",s,re.M|re.S)
            require(m is not None and "#print" not in m[0] and q not in types,name+" type "+short)
            target=private_types if q in private_names else types
            target[q] = re.sub(r"\s+"," ",m[0].removesuffix("by").strip().removesuffix(":=").strip())
        records[name] = dict(source=r["source"],olean=r["olean"],receipt=hash_file(receipt),declarations=decls)
        if private_types:
            records[name]["private_declaration_types"]=private_types
    return types, records

def verify_types():
    types, records = module_proofs("Main_Density"+name for name in MODULES)
    expected = ["theorem "+q.rsplit(".",1)[1]+" "+t for q,t in zip(ENDPOINTS,TYPES)]
    require([types[q] for q in ENDPOINTS]==expected,"Final hypotheses or conclusions changed")
    canonical = json.dumps(types,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()
    require(len(types)==78 and sha256(canonical).hexdigest()==PROOF_TYPES,"Changed density proof types")
    return types, records

def compare_grids(rows, primary):
    from density_bernstein import create
    path = Path(primary["path"])
    require(hash_file(path)==primary["sha256"]==ARCHIVED, "Unrecognized archived coefficient checker")
    original = runpy.run_path(str(path))
    require(len(rows)==8, "Eight Bernstein boxes required")
    result = []
    for i,row in enumerate(rows):
        x0,x1 = (Q(v,1000) for v in row["x_per_mille"])
        p0,p1 = map(Q,row["P"])
        k = row["polynomial"]
        nx,ny = ((3,2),(10,5))[k]
        grid = []
        for l in range(ny+1):
            p = p0+(p1-p0)*l/ny
            cap = 400*p/1243 if row["cap"]=="diluted" else Q(1,25)
            grid.append(original["transform"]([original["signs"](x0+(x1-x0)*j/nx,p,cap)[k] for j in range(nx+1)]))
        values = [b for v in zip(*grid) for b in original["transform"](v)]
        h = sha256("\n".join(map(str,values)).encode()).hexdigest()
        require(len(values)==row["coefficients"] and min(values)==Q(row["minimum"]) and
                0 < Q(row["printed_lower_bound"]) <= min(values) and h==row["vector_sha256"], "Original Bernstein grid "+str(i))
        # create() performs the independent monomial transform, verifies its exact vector,
        # and embeds its coefficients in the homogeneous identity checked by the kernel.
        s = LEAN/f"Main_DensityBernsteinBox{i}.lean"
        require(s.read_bytes()==create(i,row).encode(),"Generated Bernstein identity "+str(i))
        result.append(dict(box=i,coefficients=len(values),minimum=str(min(values)),vector_sha256=h,lean_source=hash_file(s)))
    return result

def build(rows, primary):
    grids = compare_grids(rows,primary)
    types, records = verify_types()
    return dict(result="verified",lean="4.21.0",endpoints=ENDPOINTS,endpoint_types=[types[d] for d in ENDPOINTS],
                type_register_sha256=PROOF_TYPES,modules=records,types=types,grids=grids,
                coefficients_checked=sum(r["coefficients"] for r in grids),compiled_evaluation=False,
                external_inputs={ENDPOINTS[0]:"Unweighted low-density cut theorem of Balogh, Clemen and Lidický.",
                                 ENDPOINTS[1]:"None. A cut of the specified cost is assumed on the given weighting."})

if __name__=="__main__":
    d = json.loads((ROOT/"build/catalogue-density-certificate.json").read_bytes())
    proof = build(d["rational_receipts"],d["archived_interpolation_checker"])
    (ROOT/"build/density-purchases-receipt.json").write_text(json.dumps(proof,indent=2,ensure_ascii=False)+"\n","utf8",newline="\n")
    print(f"{len(proof['grids'])} boxes, {proof['coefficients_checked']} coefficients, {len(proof['modules'])} modules, {len(proof['types'])} declaration types")
