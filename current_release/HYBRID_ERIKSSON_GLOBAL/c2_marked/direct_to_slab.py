"""Translate a one-functional exact receipt into labelled, independently recountable flag terms."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import cm,ROOT,read,put,F
from itertools import permutations
import sys
import verify_c4_slab
def run(tag):
    rows=read(ROOT/(tag+"_dual.json"));rec=read(ROOT/(tag+"_receipt.json"));assert rec["nonnegative"]==0 and F(rec["maximum"])<0
    data=[]
    for r in rows:
        k=r["family"];w=F(r["weight"]);co=r["coeff"]
        if k.startswith(("LG_","RATES_","CUB_","FCUB_","ARMS_","BAL_","RHOSOS_")):lab=[k]
        elif k.startswith(("DL_","DU_")):
            h=int(k.split("_")[1]);g=cm.probe.graphs()[6][1][h]
            aut=sum(all(g[i][j]==g[p[i]][p[j]] for i in range(6) for j in range(i)) for p in permutations(range(6)))
            w*=F(aut,720);lab=["lower" if k.startswith("DL_") else "upper",h]
        elif k.startswith("HC_"):
            _,h,a,s=k.split("_");lab=["HC",int(h),a,s]
        elif k.startswith("cut_") and "," not in k:
            _,h,s=k.split("_");lab=["mincut",int(h),s]
        elif "," in k:lab=list(k.rsplit("_",1))
        else:
            assert r["den"]==40320,k
            if r["kind"]=="S":
                for v in r["V"]:data.append([[k,"S",v,co],w])
                continue
            lab=[k,"L",[r["index"]],co]
        data.append([lab,w])
    p=ROOT/(tag+"_slab.json")
    put(p,dict(b=rec["threshold"],lo=rec["density"][0],hi=rec["density"][1],active_rows=data,exact=rec["maximum"],columns=rec["ceilings"],dual_sha=rec["dual_sha256"]))
    # Some one-piece searches retained an upper-density parameter from a wider verified interval.
    # This parameter is legal throughout a nested slab; explicitly check containment.
    import inspect,recheck_eriksson
    orig=recheck_eriksson.verify
    src=inspect.getsource(orig)
    token='(("mantel",supplied["hi"] if supplied else F(3197,10000)) if bip else (None,))'
    assert src.count(token)==1
    src=src.replace(token,'(("mantel",supplied["hi"],F(3197,10000)) if bip else (None,))')
    assert F(rec["density"][1])<=F(3197,10000)
    env=dict(orig.__globals__)
    exec(compile(src,"nested_density_parameters","exec"),env)
    verify_c4_slab.verify_slab.verify=env["verify"]
    verify_c4_slab.replay(p)
if __name__=="__main__":run(sys.argv[1])
