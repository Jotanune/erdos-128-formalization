from pathlib import Path
import math,json,os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
from fractions import Fraction as F
h=Path(__file__).resolve().parent
def sup_sqrt(z):
    assert z>=0
    d=10**14
    return F(math.isqrt(z.numerator*d*d//z.denominator)+1,d)
def audit(delta):
    T0=F(3,125);t=T0-delta;k0=4*t;I=F(1,25);M=F(203,2000)
    assert 0<delta<=F(1,10000) and F(9,16)*I<t and I/2<t
    # M=.1015 follows from suite Main_SmallCutScalar.small_cut_density,
    # j<=.04 and j<=.04+psi-t imply its two assumptions on j.
    N=lambda m:-(3+4*k0)*m*m+(1+3*k0)*m-k0
    derivative=1+3*k0-2*(3+4*k0)*M
    g=-N(M)/(1+k0)
    assert derivative>0 and g>0
    left=lambda x:x*(I+3*x*x/2-5*x/4+F(9,32))
    assert 9*F(1,3)-F(5,2)>0 and max(left(F(1,3)),left(F(3,8)))<t
    # On right, beta<=x(i+psi), deficit=(x-2/5)^2*(x/2+3/20).
    err=sup_sqrt(delta/(F(3,16)+F(3,20)))
    xl=F(2,5)-err;xh=F(2,5)+err
    yl=1-xh;yh=1-xl;kl=F(1,2)-xh;kh=F(1,2)-xl
    assert F(3,8)<xl<xh<F(1,2)
    psi=lambda x:x*(F(1,2)-x)/2
    # r=/= data; oriented conditional internal edge density.
    rlo=8*t; rhi=min(2*M,2*(I+psi(xl)-t)/yl**2)
    qhi=kh/yl
    sig=delta/(yl**2*kl)
    assert 0<qhi<rlo<=rhi<1
    # E_low[g]+E_high[(d-r)^2] <= sigma E_high d <= sigma*r
    pLow=min(1,rhi*sig/g)
    eps=sup_sqrt(rhi*sig)+rhi*pLow
    # (t-u)E_good[d] <= x*k*E_{yz} a(y,z)W(z).  xk decreasing on the shore interval.
    xkhi=xl*(F(1,2)-xl); xklo=xh*(F(1,2)-xh)
    tminusu=t/xh-I  # j>=t*y/x
    assert tminusu>0 and qhi*pLow<rlo
    Llo=tminusu/xkhi*(1-qhi*pLow/rlo)-eps/rlo
    # e=r-2 E[dW] and E(d-r)=0. Bounds deliberately retain full eps.
    assert 0<Llo<F(1,2)
    ee=rhi*(1-2*Llo)+2*eps
    hb=(ee+2*eps)/rlo
    norms=2*rlo-4*ee-(8*ee+eps)/rlo
    assert norms<=1
    cross=xh*yh*(1+2*hb-norms)/4
    bx=xh**2*hb/2
    by=yh**2*ee/2
    upper=cross+bx+by
    ifloor=t/xh-psi(xl)
    return dict(delta=delta,t=t,sharp_low_gap=g,margin_M1=g,spread_x=err,xl=xl,xh=xh,rlo=rlo,rhi=rhi,
                sigma_upper=sig,low_probability=pLow,absolute_degree_spread=eps,W_lower=Llo,uncovered_edge=ee,mean_bit_bias=hb,
                corr_square_lower=norms,cross_bill=cross,x_bill=bx,y_bill=by,new_cut_upper=upper,minimum_cut_lower=ifloor,
                contradiction=ifloor-upper,pass_all=ifloor>upper)
if __name__=='__main__':
    out={}
    for n in (24,16,14,12,11,10,9,8,7,6):
        try:a=audit(F(1,10**n));out[str(n)]=a
        except AssertionError:continue
        print(n,a['pass_all'],float(a['new_cut_upper']),float(a['minimum_cut_lower']),flush=True)
    (h/'cheap_stability.json').write_text(json.dumps(out,default=str,indent=2))

