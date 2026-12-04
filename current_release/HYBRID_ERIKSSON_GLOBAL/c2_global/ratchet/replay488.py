"""Replay a global ratchet dual at its own threshold using exact integer combinatorics."""
import inspect
import hashlib
from fractions import Fraction as F
import probe
from probe import BASE,OUT,B,LO,HI
import edge_flags as ef
import halfcut as hc
import replay as archived
import export_sos
from global_sdp import ucoeff
from common2 import json,math,np,loadp,rd
from localcuts import table

def physical_coeffs(key, coeff, kind):
    if key.startswith("gram_"):
        return kind=="S" and coeff==[1]
    direct={"k1","v6","v8a","v8b","v9","edgebase","edgesh","nebase","nesh"}
    if key in direct: return coeff==[1,-B] and (kind=="S")== (key in {"v9","edgebase","edgesh","nebase","nesh"})
    if key=="lower_density":return kind=="L" and coeff==[1,-8*B]
    dk=[(F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))]
    if key=="quartic" and kind=="L":
        for t in map(F,("1/25","2/25","7/50","11/50","7/20","11/20")):
            q0=t*(1+2*t)/(2*(1+t)**2);q2=(1+2*t+3*t*t)/(2*t*(1+t)**2);q4=-1/(2*t*(1+t)**2)
            for delta,k in dk:
                a=F(1,2)+delta
                if coeff==[-4*B*q0-2*B,-4*B*q2-2*B,-4*B*q4,q0/2,q2/2-k,q4/2,1-a,a,k,-delta]:return True
        return False
    if key in ("e2lin","e2sos"):
        if (kind=="S")!=(key=="e2sos"):return False
        bs=True
        lams=("1/100","1/40","1/20","1/12","1/8","1/5","3/10","1/2","4/5")
    elif key.startswith(("t3_","t4_")):
        if kind!="L":return False
        ix=int(key[3:]);assert ix>=0
        bs=rd("coeff_input_original.json")["rule"+key[1]+"_specs"][ix]["is_bip"]
        lams=("1/50","1/25","3/50","2/25","1/10","13/100","17/100","11/50","3/10","9/20")
    else:return False
    return any(coeff==ucoeff(B,de,k,F(l),cap) for de,k in dk for l in lams for cap in (("mantel",HI) if bs else (None,)))

def main():
    ef.T=B;hc.T=B
    rows=json.loads((OUT/"global488_dual.json").read_bytes())
    ee=table();grams=loadp("gram.pkl.gz");primitives=np.load(BASE/"edge_flags.npz")["K"]
    fresh={k:(x,d) for k,x,d in probe.obs(LO,HI)}
    rules=probe.legal_rule();checked=set()
    for r in rows:
        k=r["family"];co=list(map(F,r["coeff"]));assert F(r["weight"])>=0
        if k.startswith("HC_"):
            _,h,la,sg=k.split("_");assert F(la)>0 and set(sg)<=set("+-")
            j,x,d=next(hc.cut_vectors([(0,(int(h),la,sg))],HI,ee));assert j==k
            fresh[k]=(x,d)
        elif k.startswith("cut_") and "," not in k:
            _,h,sg=k.split("_");h=int(h);assert len(sg)**2==ee[h].shape[1]
            j,x,d=probe.cut(h,sg,ee[h],np.asarray(grams[6,h].sum(axis=1)).ravel(),ee[h].sum(axis=1))
            assert j==k;fresh[k]=(x,d)
        elif "," in k:
            key,s=k.rsplit("_",1);v=np.array([int(t) for t in s.split(",")],dtype=object)
            assert len(v)==10 and key in rules
            coef=rules[key];d=math.lcm(*(F(z).denominator for z in coef));vals=(primitives@np.array([int(z*d) for z in coef],dtype=np.int64)).astype(object)
            fresh[k]=(vals@(v[:,None]*v[None,:]).ravel(),40320*d)
        if k in fresh:
            assert r["kind"]=="L" and r["index"]==0 and co==[1] and r["den"]==fresh[k][1]
        else:
            assert r["den"]==(56 if k=="lower_density" else 40320)
            t=(k,tuple(co),r["kind"])
            if t not in checked:assert physical_coeffs(*t[:1],list(t[1]),t[2]),t;checked.add(t)
        if r["kind"]=="L":assert r["index"]>=0
    f=export_sos.evaluate; scope=dict(f.__globals__,loadp=lambda name:(None,None,fresh));exec(inspect.getsource(f),scope)
    v=scope["evaluate"](rows,"worldwide")
    sha=hashlib.sha256((OUT/"global488_dual.json").read_bytes()).hexdigest()
    result={"threshold":str(B),"density":[str(LO),str(HI)],"minimum_cut_cost":str(F(1,25)),"active_rules":len(rows),"induced_types":len(v),"nonnegative":sum(x>=0 for x in v),"maximum":str(max(v)),"display":float(max(v)),"argmax":v.index(max(v)),"ceilings":list(map(str,v)),"dual_sha256":sha}
    probe.out("global488_receipt.json",result);print(result["display"],result["argmax"],result["nonnegative"])
if __name__=="__main__":main()

