import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round2_engine import *
from types import SimpleNamespace
import round2_guide as Gd
import round2_bern as Bn

def mass_range(b):
    a,_=g.box_params(T,A,b)
    if a is None:return None
    w0=2*T/a["x"].hi;w1=min(F(1),A/a["x"].lo);half=F(1,2)
    lo=max(F(0),a["rest_lo"]);hi=F(1)
    if w0<half:lo=max(lo,(half-a["L"].hi)/(half-w0))
    if w1>half:hi=min(hi,(w1-a["L"].lo)/(w1-half))
    return (lo,hi) if lo<=hi else None

def enriched_setup(Low,High,fp=False):
    namespace=dict(Gd.env if fp else Bn.__dict__)
    base=namespace["build_rows"];bx=namespace["box"];mk=namespace["poly"];pl=namespace["plus"];sc=namespace["scale"]
    low,high=map(float,(Low,High)) if fp else (Low,High)
    def rows(a,near,rest):
        rr,opts,ex,J,Bw=base(a,near,rest)
        q,y,h,mu,u=[a[k] for k in ("q","y","h","mu","i")];u=u-a["j"]
        m=bx(low,high);ju=mk(mu,d=-(1-rest))
        rr.extend([mk(rest-low),mk(high-rest)])
        possibilities=[]
        for t in (0,F(1,2),1):
            t=float(t) if fp else t
            if low>=q.hi and low>0:possibilities.append((t*q+(1-t)*q/m,t*q))
            if 1-high>=q.hi and high<1:possibilities.append((t*q,t*q+(1-t)*q/(1-m)))
        for l,v in possibilities:
            f=l if rest else v
            # J_U=energy(Y without U), U is independent.
            edge=pl(mk(l*v*mu),sc(l*(l-v),ju))
            tt=namespace["T"]
            rr.append(pl(mk((a["j"]-tt)/y.sq(),d=-f),edge))
            rr.append(pl(mk((u-tt)/y.sq(),W=h*f),edge))
        return rr,opts,ex,J,Bw
    namespace["build_rows"]=rows
    return FunctionType(setup.__code__,namespace,argdefs=setup.__defaults__)

def run_band(b,lo,hi,N=6):
    exact=enriched_setup(lo,hi);fast=enriched_setup(lo,hi,True)
    class Lazy:
        def __init__(self,b,N,floor):self.args=(b,N,floor);self.exact=None
        def __iter__(self):
            if self.exact is None:self.exact=exact(*self.args)[1]
            return iter(self.exact)
    env=dict(combined_fast.__globals__,fsetup=fast,ExactCells=Lazy)
    f=FunctionType(combined_fast.__code__,env,argdefs=combined_fast.__defaults__)
    return f(b,N,False)

def attempt_buy(b,N=6):
    mm=mass_range(b)
    if mm is None:return {"mass_empty":True},{}
    lo,hi=mm
    if lo==hi:
        cert,diag=run_band(b,lo,hi,N)
        return ({"mass_bands":[[lo,hi,cert]]} if cert else None),diag
    # Cover all masses, including band endpoints, even if a single early
    # failure suffices to leave the box open.
    bands=[];last={}
    for i in range(4):
        l,h=lo+(hi-lo)*i/4,lo+(hi-lo)*(i+1)/4
        c,diag=run_band(b,l,h,N)
        if c is None:return None,dict(diag,failed_mass=[l,h],closed_bands=len(bands))
        bands.append([l,h,c]);last=diag
    return {"mass_bands":bands},last

