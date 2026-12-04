"""Arithmetic of the marked-neighborhood exclusion, retaining its two alternative purchases."""
from fractions import Fraction as F
from forest_guard_boxes import I,T,RHO,TILT,psi,read_boxes,BASE
import json

class Span:
    __slots__=("lo","hi")
    def __init__(self,a,b=None):
        self.lo=F(a)
        self.hi=self.lo if b is None else F(b)
        assert self.lo<=self.hi
    def __add__(self,x):
        if not isinstance(x,Span): x=Span(x)
        return Span(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):
        return Span(-self.hi,-self.lo)
    def __sub__(self,x):
        if not isinstance(x,Span): x=Span(x)
        return self+-x
    def __rsub__(self,x): return -self+x
    def __mul__(self,x):
        if not isinstance(x,Span): x=Span(x)
        values=(self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi)
        return Span(min(values),max(values))
    __rmul__=__mul__
    def __truediv__(self,x):
        if not isinstance(x,Span): x=Span(x)
        assert x.lo>0
        return self*Span(1/x.hi,1/x.lo)
    def __rtruediv__(self,x):
        return Span(x)/self

def field(box, want_witness=False, budget=False, threshold_band=None):
    lower_t, upper_t = threshold_band or (T,T)
    threshold = Span(lower_t,upper_t) if threshold_band else T
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=box
    x=Span(xl,xh);y=1-x;y2=Span(y.lo**2,y.hi**2)
    xy=Span(xl*(1-xl),xh*(1-xh))
    p=F(1,2)/y;q=1-p;h=x/y
    jl,ju=4*lower_t*y2.lo,4*upper_t*y2.hi
    sl,su=min(I,I+psi(xh)-upper_t),min(I,I+psi(xl)-lower_t)
    j=Span(min((1-z)*jl+z*sl for z in (zl,zh)),max((1-z)*ju+z*su for z in (zl,zh)))
    mu=j/y2
    if mu.hi<4*lower_t:return (0,4*lower_t-mu.hi)
    mu=Span(max(mu.lo,4*lower_t),mu.hi);r=2*mu
    s=(j-threshold)/(y2*q)
    sigma=(mu*(1-2*q)-threshold/y2)/q
    low_j=min((1-z)*jl+z*min(I,I+psi(xh)-lower_t) for z in (zl,zh))
    imin=max(il,lower_t+low_j-psi(xl))
    upper=(RHO-TILT*TILT/2)/(2*(1-TILT*TILT)) if F(1,25)/(1-TILT)**2<imin else RHO/2
    upper=min(upper,ih+xy.hi*lh)
    t=(threshold-ih+j)/(y2*q);delta=h/2-t
    cb=(upper-ih-xy/2)/y2
    C_upper=min(((cb+delta+s*q)/p).hi,
                (((upper-ih)/y2+mu-t-4*threshold*p*p)/p).hi)
    B=max(0,(s-8*threshold*p).hi)
    coef=4*(r-q).lo-B
    top=(r*sigma).hi
    if (coef>=0 and top<0) or (coef<0 and top<-(coef**2)/16):
        if budget: return (1,(coef,top))
        return (1,max(-top if coef>=0 else -coef*coef/16-top,F(0)))
    lower,upper_n=F(0),q.hi
    for _ in range(18):
        mid=(lower+upper_n)/2
        if 8*mid+coef>0 and 4*mid**2+coef*mid>=top:upper_n=mid
        else:lower=mid
    loss=max(0,C_upper)*upper_n
    defect=((r*delta).hi+loss)/h.lo
    if defect<0:return (2,-defect)
    dmax=max(q.hi,h.hi-t.lo)
    den=max(1-lh, 1-(upper-imin)/xy.lo)
    gap=max((-delta-cb).lo, (t-(upper-ih)/y2).lo)
    if den<=0:return None
    gain=min(mu.lo-q.hi*dmax-defect/den,gap-q.hi*defect/den)
    if gain<=0:return None
    if budget:
        assert q.hi <= upper_n or (8*upper_n+coef>=0 and 4*upper_n**2+coef*upper_n>=top)
        return (3,(coef,top,upper_n,(r*delta).hi,C_upper,h.lo,den,mu.lo,q.hi,dmax,gap))
    if want_witness:
        return dict(n=str(upper_n),defect=str(defect),den=str(den),gap=str(gap),room=str(gain))
    return (3,gain)

if __name__=="__main__":
    data=read_boxes({"vecindad","varianza","covarianza"},field)
    print(data["input_counts"],data["accepted"])
    (BASE/"build/forest-neighbour-boxes.json").write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="utf-8")
