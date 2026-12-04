from pathlib import Path
import os,json,sys,math,shutil
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
from fractions import Fraction as F
import numpy as np
from functools import lru_cache
ME=Path(__file__).resolve().parent;H=ME.parent;D=H/"c2_global"/"ratchet";OUT=H/"c4_master";OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(D))
import c3_cubic,c3_bal,c3,probe,balanced_safe
from local_gram import localizers,price_local
from fractional import vector
from partition_c3 import bal,arm
import density_sos
def read(p):return json.loads(p.read_bytes())
def write(n,z):(OUT/n).write_text(json.dumps(z,indent=1,default=str),"utf8")
@lru_cache(None)
def tables(lo,hi):
    return {nm:(M,d) for nm,M,d in localizers(lo,hi)}
def localrow(nm,v,lo,hi):
    x,den=tables(lo,hi)[nm];w=np.asarray(v,dtype=object);assert len(v)==x.shape[1] and any(v)
    label="LG_"+"_".join(map(str,nm))+"_"+",".join(map(str,v))
    return label,x.reshape(410,-1).astype(object)@(w[:,None]*w[None,:]).ravel(),den
def quotas(b,l,h):
    seen=set()
    for path in (ME/"quota_c3w240.json",ME/"quota_c3w240c.json"):
        for z in read(path)["rows"]:
            t,ii,ell,a,k,v,den=(z[x] for x in ("t","h","ell","a","k","v","den"));ell=F(ell)
            name="RATES_"+"_".join(map(str,(t,ii,ell,a,k,den)))+"_"+",".join(map(str,v))
            if name in seen:continue
            co=bal.coeff_bal(b,ell,a,k,l/2,h/2) if t==5 else arm.coeff(t,b,ell,a,k,h/2)
            if co is None:continue
            arr,n=vector(arm.tables()[t,ii],co,v,den);seen.add(name);yield name,arr,n
def matchrow(z,l,h,kind):
    x=density_sos.regenerate(z,l,h,kind)
    return "RHOSOS_"+kind+"_"+str(z),x[1],x[2]
def main(tag,b,l,h,limit):
    import time
    for m in (c3_cubic,c3_bal,c3,probe):
        m.OUT=OUT;m.out=write
    for path in [D/"global488_dual.json",*D.glob("c3*_dual.json")]:
        dest=OUT/path.name
        if not dest.exists() or dest.read_bytes()!=path.read_bytes():shutil.copyfile(path,dest)
    bank0=balanced_safe.bank;sep0=balanced_safe.separate
    def bank(b,l,h):
        yield from bank0(b,l,h);yield from quotas(b,l,h)
        for q in read(ME/"rooted_density_probe.json")["negative"]:yield localrow(tuple(q["tag"]),q["v"],l,h)
        for z in (F(1196,4603),l,(l+h)/2,h,F(29,100),F(31,100)):
            for kind in ("lower","upper","both"):yield matchrow(z,l,h,kind)
    def sep(p,b,l,h,s):
        yield from sep0(p,b,l,h,s)
        for _,nm,v in price_local(p,l,h):yield localrow(nm,v,l,h)
    balanced_safe.bank=bank;balanced_safe.separate=sep
    os.environ["C3_BUDGET"]=str(limit)
    c3_cubic.optimize(tag,b,l,h)
if __name__=="__main__":main(sys.argv[1],*(F(x) for x in sys.argv[2:5]),int(sys.argv[5]))

