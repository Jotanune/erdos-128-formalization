"""Exact profile and price checks for sparse halves at low density.

Use Python 3.11+ without -O. This file needs no third-party packages.
The certificate uses real intervals, including both endpoints of every
subdivision. All multivariate coefficients are rational.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb,lcm
import json

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

b=Q(1,50)
K=Q(479,5000)
R=Q(7751,40000)
h=Q(1,2)
a,v,c=Q(8535,10**5),Q(11586,10**5),Q(1410,10**5)
m=Q(12723,5000)
gamma=Q(4,27)


class P(dict):
    """Polynomial with exponents (i,j) for the first and second variable."""
    def __init__(self,x):
        if isinstance(x,dict):
            super().__init__((k,Q(t))for k,t in x.items()if t)
        else:
            assert isinstance(x,(int,Q))
            super().__init__({(0,0):Q(x)}if x else {})

    def __add__(self,x):
        d=self.copy()
        for k,r in P(x).items():d[k]=d.get(k,0)+r
        return P(d)
    __radd__=__add__

    def __neg__(self):
        return P({k:-r for k,r in self.items()})

    def __sub__(self,x):
        return self+(-x)

    def __rsub__(self,x):
        return x+(-self)

    def __mul__(self,x):
        d=Counter()
        for (i,j),r in self.items():
            for (p,q),s in P(x).items():d[i+p,j+q]+=r*s
        return P(d)
    __rmul__=__mul__

    def __truediv__(self,x):
        return self*Q(1,x)

    def __pow__(self,n):
        assert type(n)is int and n>=0
        y=P(1)
        for _ in range(n):y=y*self
        return y

    def degree(self):
        return tuple(max((k[j]for k in self),default=0)for j in range(2))

    def bern(self,box,degree=None):
        d,e=degree or self.degree()
        x,y=box
        z=[[Q(0) for _ in range(e+1)]for _ in range(d+1)]
        for (i,j),r in self.items():
            for p,f in enumerate(powers(d,i,*x)):
                for q,g in enumerate(powers(e,j,*y)):
                    z[p][q]+=r*f*g
        return z


X=P({(1,0):1})
Y=P({(0,1):1})


@cache
def powers(d,k,l,u):
    """Bernstein coordinates of (l(1-t)+u t)^k after elevation to d."""
    assert 0<=k<=d and l<=u
    return tuple(sum(comb(k,j)*l**(k-j)*u**j*comb(d-k,i-j)
                     for j in range(max(0,i-d+k),min(k,i)+1))/Q(comb(d,i))
                 for i in range(d+1))


def positive(polynomial,intervals):
    """Prove strict positivity by a finite rectangular subdivision."""
    d,e=polynomial.degree()
    depth=0
    margins=[]
    stack=[(intervals,0)]
    while stack:
        box,n=stack.pop()
        matrix=polynomial.bern(box)
        low=min(map(min,matrix))
        if low>0:
            margins.append(low)
            depth=max(depth,n)
            continue
        assert n<30 and all(matrix[i][j]>0 for i in (0,d)for j in(0,e))
        coord=n%2 if e else 0
        u,w=box[coord]
        mid=(u+w)/2
        for sl in ((u,mid),(mid,w)):
            cut=list(box)
            cut[coord]=sl
            stack.append((cut,n+1))
    return dict(degree=[d,e],cells=len(margins),depth=depth,
                lower=str(min(margins)))


def profile():
    """The short and cubic contact arguments of the article."""
    x,y=h-K,h+K
    d=2*b/x
    assert 0<K<h/2 and K*x<2*b and 0<d/x<1
    assert 4*d*K/x<h and m>0
    tau=d*(d-K)/(K*(1+d/x))
    assert tau>0
    s=X
    ell=s+(m*s+y/m)/2
    g=d*s*(K-s)
    z=(x+s)*ell
    short=((d-s)*z+g)**2+tau*(d-s)*z**2-g*z*ell
    k,u=X,Y
    M=b+a*k+v*k**2+c*k**3
    jump=b*y-x*(b+a*K+v*K**2+c*K**3)
    convex=2+2*v-3*c
    assert jump>0 and convex>0
    y=h+k
    D=2*M
    # D/y=d and L/y^2=lambda. Clear only strictly positive denominators.
    L=a*y**2+2*v*(k*y-D)*y+3*c*(k*y-D)**2-2*D*y
    slope=D*((1+v+3*c*k)*y-c*D)-(a+2*v*k+3*c*k**2)*y**2
    switch=(((k-u)**2-M)*(h-u)+b*(h+u))*y**3+L*((k-u)*y-D)*(h-u)
    long=-4*L*D*y-(L-(a+v*k+c*k**2)*y**2)**2
    box=((K,h),(Q(0),K))
    return dict(jump=str(jump),convex=str(convex),
                short=positive(short,((Q(0),K),(Q(0),Q(0)))),
                slope=positive(slope,box),switch=positive(switch,box),
                long=positive(long,box),range=positive(y*h-D,box))


def lift(f,interval):
    # Every price is a polynomial of degree at most five after clearing
    # the displayed positive factors. Multiply by a common denominator.
    data=[x[0]for x in f.bern((interval,(Q(0),Q(0))),(5,0))]
    mult=lcm(*(x.denominator for x in data))
    return tuple(int(q*mult)for q in data)


def split(values):
    # de Casteljau at t=1/2, in common scale 2^5.
    row=values
    left=[]
    right=[]
    while row:
        left.append(row[0]<<(len(row)-1))
        right.append(row[-1]<<(len(row)-1))
        row=tuple(u+v for u,v in zip(row,row[1:]))
    assert left[-1]==right[-1]
    return tuple(left),tuple(reversed(right))


def valid(price,upper=R):
    A,T,L,G=price
    assert abs(L)<=h and 8*b<upper<=h
    cases=Counter()
    depth=0
    p=2*K
    for lower,higher in ((Q(0),p),(p,Q(1))):
        # The short endpoint also satisfies both long lower bounds.
        if not lower:
            heavy={'short':(2*b*(1+X),1-X)}
        else:
            heavy={'scaled':(2*b*(1+X)**2,P(1-p*p)),
                   'cubic':(2*b+a*X+v*X**2/2+c*X**3/4,P(1))}
        for sign in (-1,1):
            alpha=h+sign*L
            beta=h-sign*L
            direct=A*X**2-sign*T*X-G
            fresh=2*b*(1+X)-upper*X
            options={}
            for name,(u,d) in heavy.items():
                proportional=fresh*(1+X)*d+X*u
                quota=(fresh-gamma*X**3)*d+X*u
                base=direct*d+alpha*u
                for mode,f in (('flat',(1+X)*base+beta*proportional),
                               ('quota',(base+beta*quota)*(1+X))):
                    options[name+'_'+mode]=lift(f,(lower,higher))
            stack=[(options,0)]
            while stack:
                rows,n=stack.pop()
                fits=[tag for tag,z in rows.items()if min(z)>=0]
                if fits:
                    cases[fits[0]]+=1
                    depth=max(depth,n)
                    continue
                # Both endpoints must pass at least one branch.
                assert all(max(v[i]for v in rows.values())>=0 for i in(0,-1))
                assert n<36
                halves={k:split(w)for k,w in rows.items()}
                for i in (0,1):
                    stack.append(({k:w[i]for k,w in halves.items()},n+1))
    return cases,depth


def tariffs(prices):
    seen=sorted(set(prices))
    counts=Counter()
    depths=[]
    for p in seen:
        chosen,n=valid(p)
        counts.update(chosen)
        depths.append(n)
    return dict(prices=len(seen),cells=sum(counts.values()),branches=dict(counts),
                depth=max(depths),gamma=str(gamma))


def adverse():
    tests=[(0,0,0,Q(40000001,10**9)), (0,-Q(39,400),h,Q(38,1000)),
        (Q(-22,1000),Q(993,10000),h,Q(3813406,10**8)),
        (Q(-22,1000),Q(975,10000),h,Q(3740499,10**8))]
    for price in tests:
        try:valid(price,Q(39,200))
        except AssertionError:continue
        raise ArithmeticError('Unsound tariff was accepted')
    return len(tests)


if __name__=='__main__':
    print(json.dumps(dict(profile=profile(),adverse=adverse()),indent=2))

