"""Lightweight exact status of the 56 geometric tests and the compilation time limit."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from pathlib import Path
import json,time,hashlib
P=Path(__file__).resolve().parent
def find(prefix,total,patterns):
 ok=[]
 for i in range(total):
  m=patterns(i);rec=P/(m+"_receipt.json")
  if not rec.exists():continue
  x=json.loads(rec.read_bytes());src=P/(m+".lean");assert hashlib.sha256(src.read_bytes()).hexdigest()==x["source"];assert x["toolchain"]=="4.21.0" and x["seconds"]<=57
  ok.append((i,x["seconds"],x["source"],x["object"]))
 return ok
jobs=[("two_slot",56,lambda i:f"HCProducts{i}"),("seven_slot",8,lambda i:f"HCPurchaseWall{i}"),("geometry_input",21,lambda i:f"HCInput{20*i}N{min(20,410-20*i)}"),("price_vectors",14,lambda i:f"HCRecordedPrices{i}")]
snap={j:find(j,n,f) for j,n,f in jobs}
r={"scope":"c3w243. Per-type physical prices require all 56 pairs and the final rows.","external_price_matches":5740,"checks":snap}
out=P/"hc_vertical_progress.json";out.write_text(json.dumps(r,indent=1),encoding="utf-8")
print({k:len(v) for k,v in snap.items()})

