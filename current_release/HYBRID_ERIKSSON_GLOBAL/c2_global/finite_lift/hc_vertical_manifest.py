"""Audit the immutable sources and kernel receipts reachable from completed HC modules."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
import json,re,hashlib,time,sys
from pathlib import Path
P=Path(__file__).resolve().parent
def get(n):return json.loads((P/n).read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 final=len(sys.argv)>1 and sys.argv[1]=="complete"
 tiles=[i for i in range(56) if (P/f"HCProducts{i}_receipt.json").exists()]
 priced=[i for i in range(14) if (P/f"HCRecordedPrices{i}_receipt.json").exists()]
 walls=[i for i in range(8) if (P/f"HCPurchaseWall{i}_receipt.json").exists()]
 roots=(["HCClosedInKernel"] if final else ["HCPriceGlue"]+[f"HCProducts{i}" for i in tiles]+[f"HCPurchaseWall{i}" for i in walls]+[f"HCRecordedPrices{i}" for i in priced])
 seen={};outside=set();frontend=re.compile(r"(?m)^import +([\w.]+)");suspect=[];inherited=[]
 def visit(m):
  if m in seen:return
  src=P/(m+".lean");txt=src.read_text(encoding="utf-8-sig");rec=P/(m+"_receipt.json");obj=P/(m+".olean");assert obj.exists(),m
  row={"src":sha(src),"obj":sha(obj)};seen[m]=row
  if rec.exists():
   x=json.loads(rec.read_bytes());assert x["source"]==row["src"] and x["object"]==row["obj"],m
   if x["seconds"]>57:raise ValueError((m,x["seconds"]))
   row["seconds"]=x["seconds"];assert x["toolchain"]=="4.21.0"
   assert "sorryAx" not in x["output"]
  else:inherited.append(m)
  if re.search(r"\b(sorry|admit|native_decide)\b",re.sub(r"/-.*?-/|--[^\n]*","",txt,flags=re.S)):suspect.append(m)
  for imp in frontend.findall(txt):
   if (P/(imp+".lean")).exists():visit(imp)
   else:outside.add(imp)
 for r in roots:visit(r)
 assert not suspect,suspect
 if final:assert len(tiles)==56 and len(priced)==14 and len(walls)==8
 result={"scope":"c3w243; 14 HC of 50 non-Gram rows","kernel_complete":final,"toolchain":"4.21.0","entry_roots":roots,"completed_two_slot_modules":tiles,"completed_seven_slot_groups":walls,"completed_full_410_price_vectors":priced,"local_module_count":len(seen),"external_imports":sorted(outside),"receiptless_imported_files":inherited,"max_receipted_seconds":max(z.get("seconds",0) for z in seen.values()),"expected_external_prices":5740,"dual_sha256":"12a05da9355fe3c11f02df4478890ac3d28958740352e55362eb57b90c5d0606","source_modules":dict(sorted(seen.items()))}
 target=P/("hc_complete_kernel_receipt.json" if final else "hc_partial_vertical_receipt.json")
 target.write_text(json.dumps(result,indent=2),encoding="utf-8")
 print(target.name,sha(target),len(tiles),len(priced),len(seen),inherited)
if __name__=="__main__":main()

