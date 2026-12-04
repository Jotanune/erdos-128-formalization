import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round2_twosides import *
from fractions import Fraction
from functools import lru_cache
import inspect
def odd(w,t,e):
    return min(e,max(0,w-t))-min(e,max(0,1-t-w))
ramp_specs=[(F(1,2),F(1,100)),(F(51,100),F(1,100)),(F(52,100),F(1,100)),(F(54,100),F(1,100)),(F(57,100),F(2,100)),(F(61,100),F(1,25)),(F(2,3),F(1,30))]
grid=sorted({F(0),F(1),F(1,6),F(1,3),F(1,2),F(2,3),F(5,6),*[w for t,e in ramp_specs for w in (t,t+e,1-t,1-t-e)]})
def tau_polys(l,r,fp=False):
    fun=float if fp else F
    cols=[]
    for T0,E0 in ramp_specs:
        t,e=fun(T0),fun(E0)
        sl=(odd(r,t,e)-odd(l,t,e))/(r-l)
        points=[l,r]+[w for w in (t,t+e,1-t,1-t-e) if l<w<r]
        off=min(odd(w,t,e)-sl*w for w in points)
        cols.append((0,-off,0,0,-sl,0,0))
    return cols
def sharpen(fn,fp):
    src=inspect.getsource(Bn.setup)
    src=src.replace("for u in range(N):","for u,(left,right) in enumerate(zip(grid,grid[1:])):")
    src=src.replace("F(u,N)","left").replace("F(u+1,N)","right")
    src=src.replace("outside=int(u<N//2)","outside=int(right<=F(1,2))")
    src=src.replace("                coeffs=","                polys=polys[:-6]+transport(left,right)+polys[-6:]\n                coeffs=")
    src=src.replace("out.append((base+bits,","out.append((base+bits+(u,),")
    env=dict(fn.__globals__,grid=list(map(float,grid)) if fp else grid,transport=lru_cache(None)(lambda l,r:tau_polys(l,r,fp)))
    exec(src,env);return env["setup"]
def edge_band(b,lo,hi,N=6):
    exact=sharpen(enriched_setup(lo,hi),False);fast=sharpen(enriched_setup(lo,hi,True),True)
    class Lazy:
        def __init__(self,b,N,floor):self.args=(b,N,floor);self.exact=None
        def __iter__(self):
            if self.exact is None:self.exact=exact(*self.args)[1]
            return iter(self.exact)
    from round2_active_lp import ActiveLP
    solver=ActiveLP()
    basecon=combined_fast.__globals__["contrast"]
    con=FunctionType(basecon.__code__,dict(basecon.__globals__,lp=solver),argdefs=basecon.__defaults__)
    env=dict(combined_fast.__globals__,fsetup=fast,ExactCells=Lazy,lp=solver,contrast=con)
    f=FunctionType(combined_fast.__code__,env,argdefs=combined_fast.__defaults__)
    return f(b,N,False)
def try_both(b):
    mr=mass_range(b)
    if mr is None:return {"mass_empty":True},{}
    first,last=mr;bands=[];diag={}
    # An unclosed mass band suffices to retain the whole projected box.
    if first==last:
        c,diag=edge_band(b,first,last)
        if c:return {"edge_bands":[[first,last,c]]},diag
        return None,dict(diag,failed_mass=mr)
    for k in range(4):
        lo=first+(last-first)*k/4;hi=first+(last-first)*(k+1)/4
        c,diag=edge_band(b,lo,hi)
        if c is None:return None,dict(diag,failed_mass=[lo,hi],closed_bands=len(bands))
        bands.append([lo,hi,c])
    return {"edge_bands":bands},diag



