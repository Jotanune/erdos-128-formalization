"""Link every archived spherical census input to its physical Lean theorem."""
import hashlib
import json
import math
import re
import sys
import zipfile
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from census import OUT, SP, read, sha

MODULES = ("Main_CensusFold","Main_CensusGram","Main_CensusTrial","Main_CensusPrice","Main_CensusBatches")
NAMESPACE = "SparseHalfSuite.Census."
BATCH_DECLS = ("bank_checks","bank_population","bank_physical","higman_member","higman_value","census_maximum")
RECEIPT = OUT/"build/census-physical.json"
BASE_FILES = ("bank.json","search.json","r2_search.jsonl","r2_holdout.json","r2_max_witnesses.json",
              "r2_census_lean.py","r2_sdp_max.py","r2_search.py","r2_delivery.json")
CENTER_FILES = ("r4_balance.json","r4_balance_stress.json","r4_dual_search.json","r4_faces.json",
                "r4_faces.zip","r4_hs_factors.zip","r4_faces.py","r4_hs.py","r4_results.json")
THRESHOLD = Fraction(7,100)

def key(units, edges):
    serialized = json.dumps([units, sorted(map(list,edges))], separators=(",",":")).encode()
    return hashlib.sha256(serialized).hexdigest()

def positive_graph(row):
    u = row["units"]
    assert u and min(u)>0 and all(type(x) is int for x in u)
    masks = [0]*len(u)
    for i,j in row["edges"]:
        assert 0<=i<j<len(u) and not (masks[i]>>j)&1
        masks[i] |= 1<<j
        masks[j] |= 1<<i
    assert all(not masks[i]&masks[j] for i,j in row["edges"])
    return masks

def ordinary_input():
    originals = read(SP/"bank.json") + [dict(name="C5plusK2",units=[8]*5+[5,5],
        edges=[[0,1],[1,2],[2,3],[3,4],[0,4],[5,6]]), read(SP/"search.json")["winners"]["clip"]["row"]]
    attack = [json.loads(line) for line in (SP/"r2_search.jsonl").read_text(encoding="utf-8-sig").splitlines()]
    holdouts = read(SP/"r2_holdout.json")
    rows = {key(r["units"],r["edges"]):r for r in originals}
    for t in attack:
        assert key(t["row"]["units"],t["row"]["edges"])==t["id"]
        rows[t["id"]]=t["row"]
    for k,t in holdouts.items():
        assert key(t["row"]["units"],t["row"]["edges"])==k
        rows[k]=t["row"]
    proof = read(SP/"r2_max_witnesses.json")
    assert len(rows)==len(proof)==1945 and set(rows)==set(proof)
    return rows,proof

def array(xs):
    return "#["+",".join(map(str,xs))+"]"

def ordinary():
    rows,proof = ordinary_input()
    fields = Counter()
    seen = set()
    normalized = defaultdict(list)
    batches = []
    for b in range(8):
        name = f"R2_Batch{b}"
        src = SP/"lean"/(name+".lean")
        obj = src.with_suffix(".olean")
        hist = read(src.with_suffix(".receipt.json"))
        raw = src.read_text(encoding="utf-8")
        assert sha(src)==hist["source"] and sha(obj)==hist["olean"]
        entries = re.findall(r"-- ([a-f0-9]{64})\s*\n(\(⟨[^\n]+?\))(?=[,\]])",raw)
        assert [k for k,_ in entries]==list(rows)[b::8]
        assert len(entries)==(244 if b==0 else 243)
        assert f"(cases.size == {len(entries)} && cases.all (fun a => bound a.1 a.2)) = true := by native_decide" in raw
        batches.append(dict(module=name,size=len(entries),source=sha(src),olean=sha(obj),receipt=sha(src.with_suffix(".receipt.json"))))
        for pos,(k,literal) in enumerate(entries):
            assert k not in seen
            seen.add(k)
            r,p=rows[k],proof[k]
            masks=positive_graph(r)
            u=r["units"]
            N=sum(u)
            d=math.gcd(*u)
            normalized[(tuple(i//d for i in u),tuple(masks))].append((b,pos,k,d))
            if "sign" in p:
                sign=int(p["sign"],16)
                price=2*sum(u[i]*u[j] for i,j in r["edges"] if (sign>>i ^ sign>>j)&1==0)
                den=1
                primal=".cut "+p["sign"]
                fields["cut"]+=1
            else:
                scale=p["scale"]
                B=p["factor"]
                assert scale>0 and len(B)==len(u) and all(len(v)==len(B[0]) and sum(x*x for x in v)<=scale**2 for v in B)
                den=scale**2
                price=sum(u[i]*u[j]*(den+sum(a*z for a,z in zip(B[i],B[j]))) for i,j in r["edges"])
                primal=f".gram {scale} "+array(map(array,B))
                fields["gram"]+=1
            assert 100*price<=7*N*N*den
            assert literal=="(⟨"+array(u)+","+array(map(hex,masks))+"⟩,"+primal+")",k
    assert fields=={"cut":1941,"gram":4} and len(seen)==1945 and len(normalized)==1944
    [((primitive,masks),both)]=[(s,v) for s,v in normalized.items() if len(v)>1]
    assert [a[:2] for a in both]==[(1,0),(7,197)] and [a[3] for a in both]==[1,300]
    duplicate=dict(primitive_units=list(primitive),adjacency_masks=list(masks),
                   edges=sorted(rows[both[0][2]]["edges"]),occurrences=[dict(batch=b,index=i,id=k,gcd=g) for b,i,k,g in both])
    hs=next(k for k,r in rows.items() if r.get("name")=="Higman_Sims" and r["units"]==[1]*100)
    assert list(rows).index(hs)==6
    return dict(archive_instances=1945,distinct_labelled_normalized=1944,
                distinct_up_to_graph_isomorphism="not counted",constructors=dict(fields),duplicate=duplicate,
                higman_sims=dict(id=hs,batch=6,index=0),batches=batches)

def centered():
    rows=read(SP/"r4_balance.json")+read(SP/"r4_balance_stress.json")+read(SP/"r4_dual_search.json")["rows"]
    bank={key(t["row"]["units"],t["row"]["edges"]):t for t in rows}
    summary=read(SP/"r4_faces.json")
    src=read(SP/"r4_delivery.json")
    assert len(rows)==1731 and len(bank)==len(summary)==1703 and list(bank)==[t["id"] for t in summary]
    assert src["sdp_certificates"]=={"rows":1731,"distinct":1703}
    with zipfile.ZipFile(SP/"r4_faces.zip") as base, zipfile.ZipFile(SP/"r4_hs_factors.zip") as hs:
        assert set(base.namelist())=={k for k,t in bank.items() if t["batch"]!="HS"}
        assert set(hs.namelist())=={k for k,t in bank.items() if t["batch"]=="HS"}
    for record in summary:
        r=bank[record["id"]]["row"]
        positive_graph(r)
        u=r["units"];n=sum(u);degree=[0]*len(u)
        for i,j in r["edges"]:
            degree[i]+=u[j];degree[j]+=u[i]
        assert 25*min(degree)>=2*n and 2500*max(degree)<=919*n
        assert Fraction(record["lo"])<=Fraction(record["hi"])<THRESHOLD
    peak=max(summary,key=lambda t:Fraction(t["hi"]))
    assert peak["hi"]==src["results"]["balanced"]["all"]["hi"] and src["results"]==read(SP/"r4_results.json")
    return dict(archive_records=len(rows),distinct_keys=len(bank),maximum_upper=peak["hi"],maximum_id=peak["id"],
                ordinary_lean_cases=0,certificate="centered reduced face with a restored eliminated coordinate and a diagonally dominant positive residual",scope="The sparse integer cut/private-diagonal Gram theorem concerns the separate ordinary bank. Published centered intervals use the archived rational face checker.")

def verified():
    old=read(SP/"r4_preservation.json")
    new=read(SP/"r4_delivery.json")["artifacts"]
    sources={n:sha(SP/n) for n in BASE_FILES+CENTER_FILES}
    assert all(old[n]==sources[n] for n in BASE_FILES)
    assert all(new[n]==sources[n] for n in CENTER_FILES)
    for n in ("r4_preservation.json","r4_delivery.json"):
        sources[n]=sha(SP/n)
    assert read(SP/"r4_delivery.json")["protected"]["sha256_baseline"]==sources["r4_preservation.json"]
    blocks=ordinary()
    reports=read(SP/"r2_delivery.json")
    assert reports["distinct_graphs"]==blocks["archive_instances"]
    for batch in blocks["batches"]:
        name=batch["module"]
        for field in ("olean","source"):
            assert reports["modules"][name][field]==batch[field]
    modules={}
    for name in MODULES:
        src=OUT/"lean_suite"/(name+".lean")
        obj=src.with_suffix(".olean")
        receipt=src.parent/"receipts"/(name+".json")
        d=read(receipt)
        assert sha(src)==d["source"] and sha(obj)==d["olean"] and d["threads"]==1 and 0<d["seconds"]<d["timeout_seconds"]<=60
        assert "version 4.21.0," in d["version"] and not re.search(r"\b(?:sorry|admit|axiom|unsafe|implemented_by)\b",src.read_text(encoding="utf-8"))
        declarations={q:set(a.split(", ")) if a else set() for q,a in re.findall(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",d["output"],re.S)}
        assert set(declarations)==set(re.findall(r"^#print axioms ([\w.]+)$",src.read_text(encoding="utf-8"),re.M))
        assert all(ax<={"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"} for ax in declarations.values())
        assert all(("Lean.ofReduceBool" in ax)==(name=="Main_CensusBatches") for ax in declarations.values())
        for dep,h in d["local_import_sha256"].items():
            assert sha(src.parent/(dep+".olean"))==h
        modules[name]=dict(source=sha(src),olean=sha(obj),receipt=sha(receipt),seconds=d["seconds"],declarations=sorted(declarations))
    assert set(modules[MODULES[-1]]["declarations"])=={NAMESPACE+n for n in BATCH_DECLS}
    separate=centered()
    return dict(threshold="7/100",ordinary=blocks,centered=separate,modules=modules,primary_source_hashes=sources,
                maximum_theorem=NAMESPACE+"census_maximum",physical_theorem=NAMESPACE+"bound_real")

def release(modules):
    result=verified()
    assert result==read(RECEIPT)
    for n,pin in result["modules"].items():
        actual=modules[n]
        assert (actual["source"],actual["olean"],actual["receipt_sha256"],actual["declarations"])==(pin["source"],pin["olean"],pin["receipt"],pin["declarations"])
    return result

if __name__=="__main__":
    result=verified()
    if sys.argv[1:]==["receipt"]:
        RECEIPT.write_bytes((json.dumps(result,indent=2,ensure_ascii=False)+"\n").encode())
    else:
        assert sys.argv[1:]==["verify"] and read(RECEIPT)==result
    print("verified 1945 archive entries, 1944 normalized labelled graphs, eight original Lean batches, physical maximum 7/100.",sha(RECEIPT))
