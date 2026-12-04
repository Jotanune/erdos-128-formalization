from coverage_jobs import P,key
from pathlib import Path
import hashlib,json,math,re,time
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
    state=json.loads((P/"job_state.json").read_bytes());assert not state["todo"]
    data=json.loads((P/"catalogue_witnesses.json").read_bytes());blocks=state["done"]
    for typ,lev in [("K",k) for k in range(8)]+[("V",8)]:
        relevant=sorted((r[2],r[3]) for r in blocks if tuple(r[:2])==(typ,lev))
        index=0
        for start,count in relevant:assert index==start;index+=count
        assert index==len(data["codes"][lev])
    extra=["FiniteIID","RootedIID","OrbitEight","Prices243","CatalogueCore","CatalogueData","CoverageGlue"]
    stages=[key(x) for x in blocks]
    glued=[f"CataloguePassK{i}" for i in range(8)]+["CataloguePassV8","Coverage243"]
    gramm=json.loads((P/"gram_modules.json").read_bytes())
    ledger=json.loads((P/"ledger_modules.json").read_bytes())
    allmods=list(dict.fromkeys(extra+stages+glued+gramm+ledger+["ExecutableCatalogue243"]+json.loads((P/"integration_modules.json").read_bytes())))
    compilation={}
    for m in allmods:
        r=json.loads((P/(m+"_receipt.json")).read_bytes())
        assert r["source"]==sha(P/(m+".lean")) and r["object"]==sha(P/(m+".olean"))
        assert r["seconds"]<=57
        src=(P/(m+".lean")).read_text(encoding="utf-8")
        assert not re.search(r"\b(native_decide|axiom|sorry|admit)\b",src),m
        for xs in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",r["output"]):
            assert set(q.strip() for q in xs.split(","))<={"propext","Classical.choice","Quot.sound"},(m,xs)
        assert not any(t in r["output"] for t in ("error:","sorryAx","Lean.ofReduceBool")),m
        compilation[m]={"source":r["source"],"object":r["object"],"seconds":r["seconds"]}
    gr=json.loads((P/"gram_family_receipt.json").read_bytes());rem=json.loads((P/"remainder_receipt.json").read_bytes())
    assert (gr["directions"],gr["host_values"],rem["max_error"],rem["other_terms"])==(360,147600,"0",50)
    out={"status":"PROVED_WITH_SCOPE","catalogue_types":410,"labelled_extension_witnesses":sum(map(len,data["transitions"])),"rooted_sources_by_size":list(map(len,data["codes"])),
         "gram_terms":360,"non_gram_terms":50,"integer_gram_table_entries":gr["compared_matrix_entries"],"direction_host_prices":147600,
         "full_dual_sha256":gr["source_dual"],"gram_host_rows_sha256":gr["host_values_sha256"],"modules":compilation,
         "max_module_seconds":max(z["seconds"] for z in compilation.values()),"kernel_axioms_at_most":["propext","Classical.choice","Quot.sound"],
         "final_statements":["Catalogue.represents","Catalogue.executableWitness","Catalogue.finite_certificate_executable","Catalogue.finite_certificate_243","Grams.sum_all_360_nonnegative","C243.Parts.two_ledgers","Grams.typed_remainder"],
         "arithmetic_sources":{s:sha(P/s) for s in ("catalogue_witnesses.json","generate_coverage.py","gram_family.py","gram_weighted_prices.json","remainder_receipt.json","gram_family_receipt.json","CatalogueData.lean","GramFamilyData.lean","LedgerParts243.lean")}}
    (P/"kernel_manifest.json").write_text(json.dumps(out,indent=2),encoding="utf-8");print(len(compilation),out["max_module_seconds"],sha(P/"kernel_manifest.json"))
if __name__=="__main__":main()

