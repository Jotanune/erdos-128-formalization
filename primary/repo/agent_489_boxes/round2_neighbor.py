import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round2_xtail import *
from round2_active_lp import ActiveLP
def controls(da,db,l,h,one):
    return [(one,d,w,d2,d*w,w2,d*w2) for d,d2 in ((da,da*da),((da+db)/2,da*db),(db,db*db)) for w,w2 in ((l,l*l),((l+h)/2,l*h),(h,h*h))]
def neighbour_setup(l,h,t,p,case,fp):
    fn=sharpen(enriched_setup(l,h,fp),fp)
    if fp:t,p=float(t),float(p)
    one=1. if fp else F(1)
    def run(b,N,floor=True):
        a,cells=fn(b,N,floor);result=[]
        for tag,poly,old,lims in cells:
            da,db,wl,wh=lims
            if case=="mass":
                regions=[(da,db,wl,min(wh,one-t),one-p),(da,db,max(wl,one-t),wh,-p)]
            else:
                regions=[(da,db,wl,min(t,wh),None),(da,min(db,p),max(t,wl),wh,None)]
            for j,(aa,bb,ll,hh,extra) in enumerate(regions):
                if aa>bb or ll>hh:continue
                if case=="mass" and j and wh<=one-t:continue
                if case=="support" and j and wh<=t:continue
                cols=poly if extra is None else poly[:-6]+[(extra,0,0,0,0,0,0)]+poly[-6:]
                pts=old if (aa,bb,ll,hh)==lims else controls(aa,bb,ll,hh,one)
                result.append((tag+(j,),cols,pts,(aa,bb,ll,hh)))
        return a,result
    return run
def last_band(b,l,h,t,p,case):
    exact=neighbour_setup(l,h,t,p,case,False);fast=neighbour_setup(l,h,t,p,case,True)
    class Lazy:
        def __init__(self,b,N,floor):self.args=(b,N,floor);self.exact=None
        def __iter__(self):
            if self.exact is None:self.exact=exact(*self.args)[1]
            return iter(self.exact)
    solver=ActiveLP()
    con=FunctionType(tcontrast.__code__,dict(tcontrast.__globals__,lp=solver),argdefs=tcontrast.__defaults__)
    env=dict(combined_fast.__globals__,fsetup=fast,ExactCells=Lazy,lp=solver,contrast=con)
    algo=FunctionType(combined_fast.__code__,env,argdefs=combined_fast.__defaults__)
    return algo(b,6,False)
def finish_box(b,t,p,previous_band):
    mr=mass_range(b)
    if mr is None:return {"mass_empty":True},{}
    l,h=mr;bands=[(l+(h-l)*k/4,l+(h-l)*(k+1)/4) for k in range(4)] if l<h else [(l,h)]
    seq=bands
    if previous_band:
        z=tuple(map(F,previous_band));assert z in seq
        seq=[z]+[w for w in seq if w!=z]
    receipts={}
    for lo,hi in seq:
        proof={}
        for case in ("mass","support"):
            ev,diag=last_band(b,lo,hi,t,p,case)
            if ev is None:return None,dict(diag,failed_mass=[lo,hi],failed_case=case)
            proof[case]=ev
        receipts[lo,hi]=proof
    return {"neighbour_bands":[[lo,hi,receipts[lo,hi]] for lo,hi in bands],"t":t,"p":p},diag

