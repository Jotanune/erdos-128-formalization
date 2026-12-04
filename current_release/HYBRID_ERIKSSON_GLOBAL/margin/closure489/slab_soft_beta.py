import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,gzip,pickle,sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import numpy as np
work=Path(__file__).resolve().parent
h=work.parents[1]
sys.path.insert(0,str(h/"audit"));import upt
sys.path.insert(0,str(h/"sources"/"second"/"verify"));import verify_zero_float as orig
refs=json.loads((h/"global"/"coeff_input_original.json").read_bytes())
types=orig.gen_tf_graphs_up_to(4)[4][1]
with gzip.open(h/"global"/"physical.pkl.gz","rb") as f:raw=pickle.load(f)
@lru_cache(None)
def caps(key,mode,vs,co):
    t=np.asarray(raw[key]).reshape(410,-1,len(co)).astype(np.int64)
    if mode=="L":
        assert len(vs)==1
        return [F(int(w),40320) for w in np.max(np.abs(t[:,vs[0],:]),axis=0)]
    assert mode=="S" and len(vs)**2==t.shape[1]
    # Sum absolute host primitive entries before bounding both flag functions by their sup norm.
    n=max(map(abs,vs))**2
    return [F(n*int(w),40320) for w in np.max(np.abs(t).sum(axis=1),axis=0)]
def der(q,t,kap,ell,theta):
    half=F(1,2);a0=theta*ell/2;a1=1-theta;a2=theta/(2*ell)
    return (half-t,half+t,a0/2,-4*q*a0-2*q,-4*q*a1,-4*q*a2-2*q,kap,-kap+a2/2,-t+a1/2)
@lru_cache(None)
def delta_coef(key,co,b,trial,hi):
    if key in ("edgebase","edgesh","nebase"):
        assert co==(1,-b)
        return (F(0),b-trial)
    assert key=="e2sos" or key.startswith("t4_")
    d=F(1,2)-co[0];kap=co[6];theta=1-2*(co[8]+d)
    assert theta>0
    ell=4*co[2]/theta
    assert ell>0 and abs(d)+abs(kap)<=F(1,2)
    assert co==der(b,d,kap,ell,theta)
    bip=key=="e2sos" or refs["rule4_specs"][int(key[3:])]["is_bip"]
    if bip and key!="e2sos":
        z=refs["rule4_specs"][int(key[3:])];assert orig.check_bipartite_pattern_set(4,types[z["ti"]],z["pats"])
    if theta!=1:
        assert bip and 0<=kap and upt.certify(theta,b,d,kap,ell,hi)[0]
        if not upt.certify(theta,trial,d,kap,ell,hi)[0]:
            theta=upt.strengthened_theta(trial,d,kap,ell,hi)
    cs=der(trial,d,kap,ell,theta)
    return tuple(abs(w-v) for w,v in zip(cs,co))
def soft(name,trial):
    cert=json.loads(name.read_bytes());b,lo,hi=map(F,(cert["b"],cert["lo"],cert["hi"]))
    assert F(23999999,10**9)<=trial<b and 8*b<lo<=hi
    D=b-trial;pay=F(0);budget={}
    for label,ww in cert["active_rows"]:
        w=F(ww);k=label[0]
        assert w>0
        if k.startswith("gram_") or k in ("lower","upper","cut_R") or k.startswith(("LG_","RHOSOS_")):cost=0
        elif k in ("C060a","C060b","C086all","C086centre","variance_edge"):
            v=list(map(int,label[1].split(",")));assert len(v)==10
            cost=D*(8 if k=="variance_edge" else 4)*hi*max(abs(i) for i in v)**2
        elif k=="HC" or k.startswith(("ARMS_","BAL_","CUB_","RATES_")):cost=8*D
        else:
            assert len(label)==4;k,mode,v,co=label;v=tuple(map(int,v));co=tuple(map(F,co))
            cs=delta_coef(k,co,b,trial,hi)
            cost=sum(t*e for t,e in zip(caps(k,mode,v,co),cs))
        loss=w*cost;pay+=loss
        group=k.split("_")[0];budget[group]=budget.get(group,0)+loss
    margin=-F(cert["exact"])
    assert margin>0
    return dict(bin=[str(lo),str(hi)],base=str(b),trial=str(trial),margin=str(margin),loss=str(pay),remaining=str(margin-pay),
      proves=pay<margin,loss_by_family={g:str(z) for g,z in budget.items() if z})
def main():
 t=sys.argv[1];b=F(241,10000) if t=="241d10000" else F(121,5000)
 d=h/"ENTREGA_489"/("global_"+t);manifest=json.loads((d/"FREEZE.json").read_bytes())
 for delta in map(F,sys.argv[2:]):
    rows=[soft(d/entry["proof"],b-delta) for entry in manifest["bins"]]
    result=dict(target=str(b-delta),improvement=str(delta),all=all(x["proves"] for x in rows),bins=rows)
    print(str(delta),result["all"],[round(float(F(v["loss"])/F(v["margin"])),5) for v in rows])
    (work/("slab_soft_"+t+"_"+str(delta.denominator)+".json")).write_text(json.dumps(result,indent=2),"utf8")
if __name__=="__main__":main()

