"""Reconstruct the 14 HC rows from labelled permutations of the 410 published hosts."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from pathlib import Path
from fractions import Fraction as F
import hashlib, gzip, json, itertools, math, pickle, sys, time
import numpy as np
P=Path(__file__).resolve().parent
R=P.parent/"ratchet"
S=P.parent.parent/"sources"/"second"
sys.path.insert(0,str(S/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
B=F(243,10000)
CAP=F(3197,10000)
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 t=time.monotonic(); types=gen_tf_graphs_up_to(8)
 records=[q for q in json.loads((R/"c3w243_dual.json").read_bytes()) if q["family"].startswith("HC_")]
 params=[]; root_rules={}; data=["import HCConcrete","namespace HybridFiniteLift.HC",""]
 pairs=list(itertools.combinations(range(6),2))
 for k,q in enumerate(records):
  nm=q["family"];_,hi,es,word=nm.split("_"); h=int(hi);ell=F(es);wt=F(q["weight"]);g=types[6][1][h]
  code=sum(g[i][j]<<ix for ix,(i,j) in enumerate(pairs))
  masks=[m for m in range(64) if all(not(g[i][j] and m>>i&1 and m>>j&1) for i,j in pairs)]
  assert len(masks)==len(word) and ell>0 and wt>0
  positive=sum(1<<m for m,s in zip(masks,word) if s=="+")
  lut=np.array([1 if (positive>>m)&1 else -1 for m in range(64)],dtype=np.int16)
  params.append((nm,ell,wt,positive,code));root_rules.setdefault(code,[]).append((k,lut))
  data.append(f'def hc{k} : Recipe := ⟨{code},{positive},{ell.numerator},{ell.denominator},by decide,by decide,{wt.numerator},{wt.denominator}⟩')
 per=np.asarray(list(itertools.permutations(range(8))),dtype=np.uint8).T
 counts=np.zeros((len(records),410,3),dtype=np.int64)
 for j,host in enumerate(types[8][1]):
  a=np.asarray(host,np.uint16);root=sum(a[per[i],per[l]]<<ix for ix,(i,l) in enumerate(pairs)); v=sum(a[per[i],per[6]]<<i for i in range(6)); w=sum(a[per[i],per[7]]<<i for i in range(6));e=a[per[6],per[7]]
  for code,rr in root_rules.items():
   ix=np.where(root==code)[0];u=v[ix];z=w[ix];edge=e[ix]
   for k,lut in rr:
    ss=lut[u]*lut[z];counts[k,j]=len(ix), np.count_nonzero((ss==1)&(edge==1)), int(sum(ss.tolist()))
 with gzip.open(R/"c3w243_catalog.pkl.gz","rb") as f:catalog=pickle.load(f)[2]
 prices=[];risk=CAP/2-4*B;assert risk>=0
 for k,(nm,ell,wt,_,_) in enumerate(params):
  vec,den=catalog[nm];row=[]
  for j, (mark,mono,sgn) in enumerate(counts[k].tolist()):
   price=(F(mono,2)+(risk*ell/2-2*B)*mark+(risk/(2*ell)-2*B)*sgn)/40320
   assert price==F(int(vec[j]),int(den)),(k,j)
   row.append(str(price))
  prices.append(row)
 data.append("def actual : List Recipe := ["+",".join(f"hc{i}" for i in range(len(records)))+"]\nend HybridFiniteLift.HC")
 (P/"HCRecipeData.lean").write_text("\n".join(data)+"\n",encoding="utf-8")
 payload=dict(names=[a[0] for a in params],primitives=counts.tolist(),prices=prices)
 (P/"hc243_permutation_counts.json").write_text(json.dumps(payload,separators=(",",":")),encoding="utf-8")
 out=dict(reference=sha(R/"c3w243_dual.json"),algorithm="All 40320 permutations, labelled six-root edge bits and a common sign table on the two free positions",rows=len(records),hosts=410,compared=len(records)*410,disagreements=0,threshold=str(B),density_cap=str(CAP),seconds=time.monotonic()-t,primitive_price_sha256=sha(P/"hc243_permutation_counts.json"))
 (P/"hc243_arithmetic_receipt.json").write_text(json.dumps(out,indent=2),encoding="utf-8");print(out)
if __name__=="__main__": main()

