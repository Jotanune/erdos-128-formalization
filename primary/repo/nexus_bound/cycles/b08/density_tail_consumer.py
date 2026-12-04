from fractions import Fraction as F
import json
from pathlib import Path
import sys

archive = Path(__file__).resolve().parents[3] / ".aporithm" / "research" / "COTA_GLOBAL_0249"
sys.path.insert(0, str(archive))
from intervalos_centrados import Box, centered_interval_type
from momentos_conjuntos import alpha_cap


I=F(2,47)
T=F(489,20000)
ETA=F(1,100)
EPS=F(13,100000)


def exact_shift(target):
    b=4*target
    u=target/(F(3,8)*F(5,8))
    a=u-b+(2*b+2*u+ETA)**2/(4*(1+b))-(2*u+ETA)*2*u
    deriv=1+(2*b+2*u+ETA)/(1+b)-8*u-2*ETA
    assert deriv>0 and a<0 and 0<EPS<ETA
    assert (ETA-EPS)**2/4<8*target*EPS and 2/(1+b)<8
    return {"low_branch_upper":str(a),"derivative_lower":str(deriv)}


def guard(a,b,P,target):
    mode=centered_interval_type([(b-a)/2])
    x=mode.variable(Box(a,b),0)
    y=1-x
    k=F(1,2)-x
    q=k/y
    h=x/y
    p=F(1,2)/y
    alpha=alpha_cap(target)
    original_j=target*y/x
    j0=(target*y-EPS*y**2*k)/x
    # The tighter zero shift follows from the original pure quadratic maximum.
    b0=4*target
    cap=target/(a*(1-a))
    lower_test=cap-b0+(b0+cap)**2/(1+b0)-4*cap**2
    if lower_test<0 and 1+2*(b0+cap)/(1+b0)-8*cap>0:
        j0=original_j
    j_cap=I+x*k/2-target
    mu0=j0/y**2
    smax=((j_cap-target)/(y*k)).hi
    rmax=(2*j_cap/y**2).hi
    delta=(2*mu0-q).lo
    H_hi=max(0,smax-(8*target*p).lo)
    D=4*delta-H_hi
    c=4+4*target
    C0=(((P-I+j0-target)/y**2-(target-I+j0)/(y*k))/p/h).hi
    C0=max(F(0),C0)
    J0=(mu0*(1-2*(target-I+j0)/(x*k))).hi
    slope=((1-2*(target-I+2*j0)/(x*k))/y**2).hi
    charge=rmax*(x/(y**2*k)).hi
    gains=[]
    for n0 in map(F,("0","1/400","1/200","3/400","1/100","3/200","1/50","3/100","1/25")):
        a0=D+2*c*n0
        if a0>0 and n0*(D+c*n0)>=0 and slope+C0*charge/a0<0:
            gains.append((C0*n0,n0,slope+C0*charge/a0))
    if not gains:
        return {"state":"degree_price_slope_open"}
    charge0,n0,deriv=min(gains)
    ceiling=J0+charge0
    if ceiling<0:
        return {"state":"covered", "gap":str(-ceiling), "mode":"old_price"}
    A=x*(I+2*k*P)/(2*y)
    needed=((target-A)/k**2).lo
    guard=(mu0-alpha*q/(2*y)).lo
    F0=max(F(0),min(needed,guard))
    if F0>=smax:
        return {"state":"covered","gap":str(F0-smax),"mode":"convex_domain"}
    H=q.lo*F0+(target/y**2).lo*F0/(smax-F0)
    linear=(mu0.lo/smax)*F0
    return {"state":"covered" if H>ceiling else "open","gap":str(H-ceiling),
            "linear_gap":str(linear-ceiling),"min_F":str(F0),"max_J":str(ceiling),
            "price_slope":str(deriv),"n_guard":str(n0)}


if __name__=="__main__":
    upper=F(sys.argv[1]) if len(sys.argv)>1 else F(3,20)
    count=int(sys.argv[2]) if len(sys.argv)>2 else 8
    assert 1<=count<=24
    lo,hi=F(3,8),F(4339,10000)
    target=F(sys.argv[3]) if len(sys.argv)>3 else T
    exact=exact_shift(target)
    results=[]
    for j in range(count):
        a,b=(lo+(hi-lo)*F(k,count) for k in (j,j+1))
        results.append({"x":list(map(str,(a,b))),**guard(a,b,upper,target)})
    record={"target":str(target),"P_cap":str(upper),"shifted_moment":exact,"results":results}
    Path(f"cycles/b08/density_cap_{upper.numerator}_{upper.denominator}_{count}_T{target.numerator}_{target.denominator}.json").write_text(
        json.dumps(record,indent=2)+"\n",encoding="utf-8")
    print("cap",upper,"target",target,"closed",sum(v["state"]=="covered" for v in results),"of",count)
    print([(v["x"][0],v["state"],float(F(v["gap"])) if "gap" in v else None) for v in results])
