"""Audit the Lean proofs independently of the two integer-price reconstructions."""
from pathlib import Path
import os,json,hashlib,re
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
P=Path(__file__).resolve().parent
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 modules="HCPhys HCPair HCConcrete HCRecipeData HCInteger HCHostZero HCCoverSearch HCSparse HCExample365 HCTwoSlots HCProfiles HCCompleteBipartite HCLedger HCRank".split()
 checked={}
 for m in modules:
  r=json.loads((P/(m+"_receipt.json")).read_bytes());s=P/(m+".lean");o=P/(m+".olean")
  assert r["source"]==sha(s) and r["object"]==sha(o) and r["seconds"]<=57
  assert not re.search(r"\b(native_decide|axiom|sorry|admit)\b",s.read_text(encoding="utf-8"))
  for xs in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",r["output"]):
   assert set(q.strip() for q in xs.split(","))<={"propext","Classical.choice","Quot.sound"},(m,xs)
  assert all(q not in r["output"] for q in ("sorryAx","Lean.ofReduceBool","error:"))
  checked[m]=r
 assert sha(P/"HCPhys.lean")==sha(P.parent.parent/"c2_physical"/"HCPhys.lean")
 pr=[("hc243_arithmetic_receipt.json","primitive_price_sha256","hc243_permutation_counts.json"),("hc243_factorized_receipt.json","sha256_factorized","hc243_factorized.json"),("hc_sparse_support_receipt.json","sha256","hc_sparse_support.json")]
 for rec,key,dat in pr: assert json.loads((P/rec).read_bytes())[key]==sha(P/dat)
 other=json.loads((P/"hc243_remaining36.json").read_bytes());assert other["hosts"]==410 and other["other_terms"]==36 and other["max_error"]=="0"
 out=dict(status="PROVED_WITH_SCOPE",domain="finite weighted unit-capacity simplex; beta >= 243/10000; rho <= 3197/10000",source_dual=sha(P.parent/"ratchet/c3w243_dual.json"),previous_manifest=sha(P/"kernel_manifest.json"),physically_linked_HC_rows=14,all_8_position_prices_as_integer_permutation_expression=5740,concrete_kernel_price_entries=71,standalone_integer_cross_checks_per_entry=2,remaining_non_Gram_non_HC_terms=36,axioms_at_most=["propext","Classical.choice","Quot.sound"],compiled=checked,external_receipts={f:sha(P/f) for f,_,_ in pr}|{"hc243_remaining36.json":sha(P/"hc243_remaining36.json")},scope="HC prices for all 410 hosts have two external exhaustive replays. The in-kernel source explicitly checks 71 numerical HC prices and the arithmetic semantics for all 5740. The independent Gram recount and its outstanding semantic table match are recorded in the previous manifest.")
 f=P/"hc_kernel_receipt.json";f.write_text(json.dumps(out,indent=2),encoding="utf-8");print(len(checked),max(v["seconds"] for v in checked.values()),sha(f))
if __name__=="__main__":main()

