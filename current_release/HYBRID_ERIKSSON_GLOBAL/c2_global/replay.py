"""Exact replay. Prices are regenerated from named physical inequalities; no numeric solver is called."""
from edge_flags import *
from localcuts import table
from fractions import Fraction as F
import hashlib,inspect
from functools import lru_cache
import export_sos
from global_sdp import ucoeff
from density_split import density_tables
def generated(rules0,lo,hi):
    from trial import observations,cutrow
    from local_extra import extra_rows
    from halfcut import cut_vectors
    allnew={**{k:(v,d) for k,v,d in observations(lo,hi)},**{k:(v,d) for k,v,d in extra_rows(lo,hi)}}
    aq=np.load(HERE/"edge_flags.npz")["K"];gg=loadp("gram.pkl.gz");ee=table()
    coeff=rules();old=locread("pilot.json")
    for row in rules0:
        k=row["family"]
        if k.startswith("HC_"):
            _,h,la,sg=k.split("_");j,v,d=next(cut_vectors([(0,(int(h),la,sg))],hi,ee));assert k==j;allnew[k]=(v,d)
        elif k.startswith("cut_") and "," not in k:
            _,h,sg=k.split("_");h=int(h);assert len(sg)**2==ee[h].shape[1] and set(sg)<=set("+-")
            j,v,d=cutrow(h,sg,ee[h],np.asarray(gg[6,h].sum(axis=1)).ravel(),ee[h].sum(axis=1));assert j==k;allnew[k]=(v,d)
        elif "," in k and k.rsplit("_",1)[0] in coeff:
            name,sv=k.rsplit("_",1);v=np.array([int(x) for x in sv.split(",")],dtype=object);assert len(v)==10
            co=coeff[name];d=math.lcm(*(F(z).denominator for z in co));X=(aq@np.array([int(z*d) for z in co],dtype=int)).astype(object)
            allnew[k]=(X@(v[:,None]*v[None,:]).ravel(),40320*d)
    return allnew
def check_old(k,co,R):
    cert=rd("coeff_input_original.json");base={"k1","v6","v8a","v8b","v9","edgebase","edgesh","nebase","nesh"}
    if k.startswith("gram_"):return R["kind"]=="S" and co==[1]
    if k in base:return co==[1,-T]
    if k=="lower_density":return co==[1,-8*T]
    if k.startswith(("e2","t3_","t4_")):
        lam=list(map(F,("1/100","1/40","1/20","1/12","1/8","1/5","3/10","1/2","4/5","1/50","1/25","3/50","2/25","1/10","13/100","17/100","11/50","3/10","9/20")))
        bip=True if k.startswith("e2") else cert["rule"+k[1]+"_specs"][int(k[3:])]["is_bip"]
        for de,kap in ((F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))):
            for l in lam:
                for cap in (("mantel",F(3197,10000)) if bip else (None,)):
                    if co==ucoeff(T,de,kap,l,cap):return True
    return False
def replay(tag):
    start=time.monotonic();rec=locread(tag+".json");lo,hi=map(F,rec["density"]);rules0=locread(tag+"_dual.json")
    floor=F(2,47)-F(3,20)*(hi/2-F(151,1000));assert floor*(1-F(1,68))**2>F(1,25)
    allnew=generated(rules0,lo,hi)
    # Catalog entries beyond new localizers must match the validated baseline exactly.
    with gzip.open(OLD/"master_EG_489_20000_catalog.pkl.gz","rb") as f:trusted=pickle.load(f)[2]
    allnew={**trusted,**allnew};newactive=[];oldok=set()
    for R in rules0:
        k=R["family"];co=list(map(F,R["coeff"]));assert F(R["weight"])>=0
        if k in allnew:
            assert R["kind"]=="L" and R["index"]==0 and R["den"]==allnew[k][1] and co==[1]
            newactive.append(k)
        else:
            assert R["den"]==40320 or (k=="lower_density" and R["den"]==56)
            ky=(k,tuple(co),R["kind"])
            if ky not in oldok:
                assert check_old(k,co,R),k;oldok.add(ky)
    origin=export_sos.evaluate
    ns=dict(origin.__globals__);ns["loadp"]=lambda _: (None,None,allnew)
    exec(inspect.getsource(origin),ns);v=ns["evaluate"](rules0,"local")
    worst=max(v);assert worst<0,(float(worst),v.index(worst))
    sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
    result=dict(domain=rec["density"],target=str(T),negative=sum(q<0 for q in v),maximum=str(worst),display=float(worst),argmax=v.index(worst),minimum=str(min(v)),active=len(rules0),new_active=sorted(set(newactive)),ceilings=list(map(str,v)),seconds=time.monotonic()-start,dual_sha256=sha(HERE/(tag+"_dual.json")),table_hash={f:sha(HERE/f) for f in ("localcut.pkl.gz","edge_flags.npz")})
    localout(tag+"_receipt.json",result);print(tag,"exact",float(worst),v.index(worst),len(v),flush=True)
if __name__=="__main__":replay(sys.argv[1])
