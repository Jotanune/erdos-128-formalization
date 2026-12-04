import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import hashlib,json
from pathlib import Path
from fractions import Fraction as F
work=Path(__file__).resolve().parent
h=work.parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_bytes())
def main():
 d=h/"ENTREGA_489/global_3d125";f=d/"FREEZE.json";m=load(f)
 assert F(m["target"])==F(3,125) and m["conclusion"]=="strict" and m["independently_compared"]==4510
 for name,value in m["files"].items():assert sha(d/name)==value,(name,value)
 fp=work/"cheap_endpoint_lean_receipt.json";assert sha(fp)=="5bab9fc121a381f426aec77c7b4164a827c8849d338dfe66e18e9f66c5626ad6"
 lr=load(fp)
 for n in ("CheapEndpoint","CheapPrintedBridge","PhysicalCheapSites","RootCutIdentity"):
  assert sha(work/(n+".lean"))==lr["modules"][n]["lean"] and sha(work/(n+".olean"))==lr["modules"][n]["olean"]
 a=load(work/"slab_orbit_c5window240_1d1000000000.json");b=load(work/"cheap_23999999_slab_counter.json");assert a["all"] and b["all"] and len(a["bins"])==len(b["bins"])==len(m["bins"])==11
 target=F(23999999,10**9);assert F(b["b"])==F(a["trial"])==target
 bins=[];last=F(1243,5000);maxratio=F(0);maxfinal=None
 for z,k,y in zip(m["bins"],a["bins"],b["bins"]):
  old,ind=load(d/z["proof"]),load(d/z["independent"])
  assert len(old["columns"])==len(ind["columns"])==len(y["column"])==410
  x,u=map(F,y["bin"]);assert last==x<u and F(z["l"])==F(k["lo"])==x and F(z["h"])==F(k["hi"])==u
  assert z["proof"]==Path(y["base_file"]).name and y["sha256"]==sha(d/z["proof"])
  assert all(F(v)==F(w) for v,w in zip(old["columns"],ind["columns"]))
  assert ind["differences"]==0 and F(z["maximum"])==F(ind["certified_max"])==max(map(F,old["columns"]))==-F(k["margin"])
  assert sum(F(n) for n in k["family_slacks"].values())==F(k["loss"])<F(k["margin"])
  top=max(map(F,y["column"]));assert top<0 and top==F(y["max"]) and y["negative"]==410
  maxfinal=top if maxfinal is None else max(maxfinal,top);maxratio=max(maxratio,F(k["loss"])/F(k["margin"]));last=u
  bins.append(dict(l=str(x),h=str(u),base_sha256=sha(d/z["proof"]),counter_sha256=sha(d/z["independent"]),base=z["proof"],base_comparison=z["independent"],original_max=z["maximum"],slack_margin=k["remaining"],new_max=str(top)))
 assert last==F(3197,10000) and maxratio<F(85,100)
 local=("BELOW_024.md","slab_orbit_c5window240_1d1000000000.json","cheap_23999999_slab_counter.json","slab_soft_beta.py","slab_column_transfer.py","slab_root_counter.py","slab_root_orbit.py","freeze_cheap_below.py")
 assets=("global/physical.pkl.gz","c2_global/edge_flags.npz","global/coeff_input_original.json","audit/upt.py","sources/second/verify/verify_zero_float.py")
 result=dict(assertion="For all finite simple triangle-free graphs with real normalized nonnegative weights, beta < 23999999/1000000000.",strict=True,target=str(target),
   previous_freeze=str(f.relative_to(h)),previous_freeze_sha256=sha(f),cheap_lean_sha256=sha(fp),
   old_prices_recompared=4510,new_prices_checked=4510,max_new_price=str(maxfinal),largest_fraction_of_old_slack_spent=str(maxratio),bins=bins,
   analytic_external_inputs=["BCL published 1.2(a) on the normalised residual","BCL 1.2(b,c), density tails","centered residual completions available in C060/C084/C086","Eriksson weighted physical purchase inequalities"],
   formal_scope="Cheap-cut theorem and reduction including finite density tails compiled end-to-end. Central arithmetic certificate has two exact checks; full graph-to-table identification remains outside the Lean kernel.",
   local_sha256={n:sha(work/n) for n in local},upstream_tables={n:sha(h/n) for n in assets})
 out=work/"cheap_23999999_FREEZE.json"
 encoded=(json.dumps(result,indent=2)+"\n").encode()
 if out.exists():assert out.read_bytes()==encoded
 else:out.write_bytes(encoded)
 print(sha(out),str(maxfinal),float(maxratio))
if __name__=="__main__":main()
