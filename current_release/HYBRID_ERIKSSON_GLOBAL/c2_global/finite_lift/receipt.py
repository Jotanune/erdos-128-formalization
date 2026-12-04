from pathlib import Path
import os,json,hashlib
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
HERE=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    report={}
    for mod in ("FiniteIID","RootedIID","OrbitEight","Prices243"):
        rec=json.loads((HERE/(mod+"_receipt.json")).read_bytes());assert 0<rec["seconds"]<57
        assert rec["source"]==sha(HERE/(mod+".lean")) and rec["object"]==sha(HERE/(mod+".olean"))
        assert "sorryAx" not in rec["output"] and "error:" not in rec["output"]
        report[mod]=rec
    data=json.loads((HERE/"concrete_gram_receipt.json").read_bytes());assert data["max_difference"]==0 and len(data["raw"])==410
    c=json.loads((HERE/"catalogue_receipt.json").read_bytes());assert c["count"]==5602
    inputs={n:sha(HERE/n) for n in ("catalogue_witnesses.json","verify_catalogue.py","concrete_gram_receipt.json","price_ledger.py","concrete_gram.py","GramFragment.txt","NumberingFragment.txt","PROOF.md")}
    out={"lean":report,"inputs":inputs,"catalogue_count":c["count"],"concrete_gram_types":410,"scope":"finite iid orbit and Gram, concrete gram_6_1 and 410 strict ledger signs; full row quotation and in-kernel catalogue witness remain open"}
    (HERE/"receipt.json").write_text(json.dumps(out,indent=2),encoding="utf-8");print([(k,round(v["seconds"],2)) for k,v in report.items()],sha(HERE/"receipt.json"))
if __name__=="__main__":main()

