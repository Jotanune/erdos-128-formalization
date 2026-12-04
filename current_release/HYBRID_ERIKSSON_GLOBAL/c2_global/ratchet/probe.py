from pathlib import Path
import os,sys,inspect
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="1"
OUT=Path(__file__).resolve().parent
BASE=OUT.parent;sys.path.insert(0,str(BASE))
from common2 import *
import trial as engine,edge_flags as ef,halfcut as hc
from localcuts import table
from types import SimpleNamespace
import global_sdp
B=F(488,20000)
LO=F(1243,5000);HI=F(3197,10000)
def out(name,obj):(OUT/name).write_text(json.dumps(obj,default=str,indent=1),encoding="utf-8")
def legal_rule():
    ans=ef.rules()
    ans.pop("cut_R_B09")
    ans["cut_R"]=[-F(2,25),F(1,2),F(-1,2),F(-1,2),F(4,47),0,0]
    return ans
def cut(h,sign,E,tot,ed):
    z=np.array(list(sign));assert set(z)<=set("+-");s=(z[:,None]==z[None,:]).ravel()
    return f"cut_{h}_{sign}",25*(E@s)-2*tot,50*40320
def obs(lo,hi):
    AR=table();GG=loadp("gram.pkl.gz");old=locread("cutpilot.json");ss=set()
    for vals in old.values():ss.update((z["h"],z["sign"]) for z in vals if z["sl"]<1e-8)
    for h,E in enumerate(AR):
        tot=np.asarray(GG[6,h].sum(axis=1)).ravel();ed=E.sum(axis=1)
        for tag,z in (("DL",lo),("DU",hi)):
            co=(1 if tag=="DL" else -1);yield (f"{tag}_{h}",co*(z.denominator*ed-z.numerator*tot),40320*z.denominator)
        for _,sign in sorted(k for k in ss if k[0]==h):yield cut(h,sign,E,tot,ed)
def build(cfg,b):
    # Reuse the original and bipartite-cap UPT kernels at b; discard all regional extra rows.
    S,cat,raw,nams,_=global_sdp.build("E",b)
    keys=set(loadp("physical.pkl.gz"));keep=[i for i,z in enumerate(cat) if z[0]=="lower_density" or z[0] in keys]
    assert all(nm[0].startswith("gram_") or nm[0] in keys for nm in nams)
    return S[keep],[cat[i] for i in keep],raw,nams,{}
def main():
    ef.T=B;hc.T=B
    code=inspect.getsource(engine.trial).replace('    from local_extra import extra_rows\n    for k,v,d in extra_rows(lo,hi):add(k,v,d)','')
    code=code.replace('HERE/(tag+"_catalog.pkl.gz")','OUT/(tag+"_catalog.pkl.gz")').replace('HERE/(tag+"_primal.npz")','OUT/(tag+"_primal.npz")')
    # Centered half-cut bank and dynamic cuts derive their coefficients from B and HI.
    # Initial PSD directions on older beta-dependent rows are not imported unless the coefficient tuple matches.
    scope=dict(engine.trial.__globals__,OUT=OUT,localout=out,T=B,rules=legal_rule,observations=obs,cutrow=cut,prior=SimpleNamespace(build=build))
    exec(compile(code,"retargeted_trial","exec"),scope)
    scope["trial"]("global488",LO,HI,22)
if __name__=="__main__":main()
