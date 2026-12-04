"""Cross-check eight-host prices by canonizing a six-vertex graph and its two attachment masks.
The ordered outer slots follow Equiv.Perm.decomposeFin, exactly as in HCProfiles.split_profiles.
"""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from pathlib import Path
from itertools import permutations,combinations
import json,time,sys,hashlib
from collections import defaultdict,Counter
from fractions import Fraction as F
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent.parent/"sources"/"second"/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
def apply_swap(a,v):return a if v==0 else 0 if v==a else v
def main():
 t=time.monotonic();gs=gen_tf_graphs_up_to(8);raw=json.loads((P/"hc243_permutation_counts.json").read_bytes());names=raw["names"]
 perm6=list(permutations(range(6)));pairs=list(combinations(range(6),2))
 core=lambda g,p:sum(g[p[i]][p[j]]<<k for k,(i,j) in enumerate(pairs))
 inverse={};autos={}
 for i,g in enumerate(gs[6][1]):
  base=core(g,range(6));autos[i]=[]
  for p in perm6:
   word=core(g,p)
   if word==base:autos[i].append(p)
   invp=tuple(p.index(k) for k in range(6))
   if word in inverse:assert inverse[word][0]==i
   else:inverse[word]=(i,invp)
 programs=[];rootnames=[]
 for name in names:
  _,sid,ell,sgn=name.split("_");sid=int(sid);assert F(ell)==F(1,16);g=gs[6][1][sid]
  masks=[m for m in range(64) if all(not(g[i][j] and m>>i&1 and m>>j&1) for i,j in pairs)]
  programs.append({m:s for m,s in zip(masks,sgn)});rootnames.append(sid)
 def move(m,p):return sum(((m>>p[i])&1)<<i for i in range(6))
 cah={};hc=[];seen=set();ledger_by_host=[];zero_by_host=[];sparse_core=0
 for h,G in enumerate(gs[8][1]):
  cases=[];sums=[0]*14
  bysid=Counter()
  for a in range(8):
   for b in range(7):
    y=apply_swap(a,b+1);r=[apply_swap(a,apply_swap(b,k+1)+1) for k in range(6)]
    assert len(set(r+[a,y]))==8
    word=core(G,r);sid,p=inverse[word];rr=[r[k] for k in p]
    assert core(G,rr)==core(gs[6][1][sid],range(6))
    left=sum(G[k][a]<<i for i,k in enumerate(rr));right=sum(G[k][y]<<i for i,k in enumerate(rr));e=G[a][y]
    defq=(sid,left,right,e);seen.add(defq);cases.append([sid,sum(c<<(3*i) for i,c in enumerate(p)),left,right,e]);bysid[sid]+=1
    if defq not in cah:
     res=[]
     for sid2,sig in zip(rootnames,programs):
      if sid2!=sid:res.append(0);continue
      m0=0
      for u in autos[sid]:
       eq=sig[move(left,u)]==sig[move(right,u)]
       m0+=(320000 if eq and e else 0)-29851+(289664 if eq else -289664)
      res.append(m0)
     cah[defq]=res
    sums=[x+y for x,y in zip(sums,cah[defq])]
  assert all(F(v,40320*640000)==F(raw["prices"][k][h]) for k,v in enumerate(sums))
  ledger_by_host.append(sums);hc.append(cases);zero_by_host.append([k for k,v in enumerate(rootnames) if v not in bysid])
 output=dict(core_autos={str(k):a for k,a in autos.items()},outer_pairs=hc,charged_numerators=ledger_by_host,incidence_zeros=zero_by_host)
 path=P/"hc243_factorized.json";path.write_text(json.dumps(output,separators=(",",":")),encoding="utf-8")
 hashv=hashlib.sha256(path.read_bytes()).hexdigest()
 rec=dict(conditional="ordered first-free and second-free slots; canonical six-root adjacency and two attachment masks",eight_hosts=410,rows=14,checked_columns=5740,exact_disagreements=0,ordered_outer_cases=56*410,distinct_profiles=len(seen),profiles_on_active_cores=sum(k[0] in rootnames for k in seen),core_types=38,distinct_active_cores=len(set(rootnames)),integer_scale=640000*40320,vanishing_columns_by_absent_core=sum(map(len,zero_by_host)),sha256_factorized=hashv,seconds=time.monotonic()-t)
 print(rec);(P/"hc243_factorized_receipt.json").write_text(json.dumps(rec,indent=2),encoding="utf-8")
if __name__=="__main__":main()

