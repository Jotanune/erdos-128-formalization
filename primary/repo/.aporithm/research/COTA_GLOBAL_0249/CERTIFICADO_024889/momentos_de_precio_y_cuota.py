"""Cotas por intervalos y separación de las filas de un mismo corte.

Sin dependencias externas para verificar. Las operaciones se hacen sobre
Fraction en el verificador y sobre flotantes durante la búsqueda.
"""
from fractions import Fraction as F
from itertools import pairwise


class Interval:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        self.lo = F(lo) if type(lo) is int else lo
        self.hi = self.lo if hi is None else (F(hi) if type(hi) is int else hi)

    def __add__(self, other):
        b = interval(other)
        return Interval(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -interval(other)

    def __rsub__(self, other):
        return interval(other) + -self

    def __mul__(self, other):
        b = interval(other)
        vals = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = interval(other)
        assert b.lo > 0
        return self * Interval(1/b.hi, 1/b.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def __pow__(self, power):
        assert self.lo >= 0
        return Interval(self.lo**power, self.hi**power)


def interval(v):
    return v if isinstance(v, Interval) else Interval(v)


def cubic_range(x, I, T):
    def value(v):
        return v*(I+v*(1/2-v)/2)-T if isinstance(v,float) else v*(I+v*(F(1,2)-v)/2)-T
    def slope(v):
        return I+v/2-3*v*v/2
    a,b=x.lo,x.hi
    B=(value(a),value(a)+(b-a)*slope(a)/3,
       value(b)-(b-a)*slope(b)/3,value(b))
    return Interval(min(B),max(B))


def box_data(x,z,exact=False):
    num=F if exact else lambda a,b=1:a/b
    T,I,P,ell=(num(24889,1000000),num(2,47),num(8517,53300),num(1,50))
    k=4*T
    U=cubic_range(x,I,T)
    if U.hi<0:
        return None
    U=Interval(max(0,U.lo),U.hi)
    y=1-x; p=num(1,2)/y; q=1-p; h=x/y
    Z=z*U/y
    # xy es monótono en toda la caja x<=1/2.
    xy=Interval(x.lo*(1-x.lo), x.hi*(1-x.hi))
    mu=(T+Z)/xy; r=2*mu; gap=r-q
    sigma=Z/(y**2*q)
    delta=(1-z)*U/(x*y**2*q)
    cb=(P-I-xy/2)/y**2
    C=(cb+delta+(r+sigma)*q)/p
    # Se usa un solo test de precio sobre masa ell.
    small=(q-ell)/(1-ell)
    assert small.lo>=0 and small.hi<num(1,2)
    W=(1-2*small)*ell**2/4+(q-ell)**3/(3*(1-ell))
    line=(-q*delta-small*cb-W-ell*small*q)/(ell*(1-small))
    ratio=small/(1-small)
    return dict(T=T,k=k,ell=ell,q=q,p=p,h=h,g=gap,r=r,sigma=sigma,
                delta=delta,cb=cb,C=C,line=line,ratio=ratio)


def clip(poly, a, b, c):
    """Semiplano a*v+b*u <= c, conservando los bordes."""
    if not poly:
        return []
    result=[]
    for start,end in zip(poly[-1:]+poly[:-1],poly):
        s=a*start[0]+b*start[1]-c
        e=a*end[0]+b*end[1]-c
        if (s>0)!=(e>0):
            ratio=s/(s-e)
            result.append(tuple(u+ratio*(v-u) for u,v in zip(start,end)))
        if e<=0:
            result.append(end)
    return result


def polygons(data):
    q,p,h=data['q'],data['p'],data['h']
    for high in (False,True):
        left,right=(0,(h/2+data['delta']-q).hi) if high else (-q.hi,0)
        if right<left:
            continue
        poly=[(left,-1),(right,-1),(right,1),(left,1)]
        # u=c-h/2, v=d-q. OPT obliga a u>=d-h/2.
        poly=clip(poly,1,-1,(h/2-q).hi)
        poly=clip(poly,0,1,data['delta'].hi if high else h.hi/2)
        # Se amplía el polígono de cada caja al relajar sus interceptos.
        for cheap in (True,False):
            if cheap:
                slope=data['ratio'].lo if high else data['ratio'].hi
                piece=clip(poly,slope,1,data['line'].hi)
            else:
                slope=data['ratio'].hi if high else data['ratio'].lo
                piece=clip(poly,-slope,-1,-data['line'].lo)
            if piece:
                yield high, cheap, piece


def root_rows(data,high,cheap,v,u):
    """Evaluación flotante en una caja puntual para descubrir multiplicadores."""
    q,p,g,r,sigma,delta,cb,C=(data[k].lo for k in ('q','p','g','r','sigma','delta','cb','C'))
    k=data['k']
    pure=q*(g+sigma)+((r+sigma-2*q) if high else (2*k*p-2*q))*v
    pure-=(1 if high else 1+3*k/2)*v*v
    field=(q+v)*(u+delta)-(0 if high else C*v+k*v*v)
    return (pure,field,cb-u,data['ell']-int(cheap),v-g)


def upper(data, dual, high, cheap, poly):
    """Máximo de un mayorante cuadrático. En cada lado es un polinomio de grado dos."""
    B,H,G,L=dual
    q,p,g,r,sigma,delta,cb,C=(data[k] for k in ('q','p','g','r','sigma','delta','cb','C'))
    k=data['k']
    constant=g*(q-L)+q*sigma+B*q*delta+H*cb+G*(data['ell']-int(cheap))
    lb=(r+sigma-2*q) if high else 2*k*p-2*q
    linear=lb+L+B*(delta if high else delta-C)
    a=constant.hi; b=linear.hi if high else linear.lo
    c=-1 if high else -(1+3*k/2+B*k)
    coeff=B*q-H
    mean=(coeff.lo+coeff.hi)/2
    a+=(coeff.hi-coeff.lo)/2  # |u|<=1 en los polígonos exteriores.
    def value(v,u): return a+b*v+c*v*v+(mean+B*v)*u
    prices=[value(v,u) for v,u in poly]
    best=max(prices)
    for (v,u),(w,z),pv,pw in zip(poly,poly[1:]+poly[:1],prices,prices[1:]+prices[:1]):
        quad=c*(w-v)**2+B*(w-v)*(z-u)
        slope=pw-pv-quad
        if quad<0 and 0<slope<-2*quad:
            best=max(best,pv-slope*slope/(4*quad))
    return best


def bound_on_box(x,z,dual,exact=False):
    data=box_data(x,z,exact)
    if data is None:
        return None
    return max(upper(data,dual,h,c,poly) for h,c,poly in polygons(data))
