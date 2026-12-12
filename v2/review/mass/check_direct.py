"""Direct polynomial expansion. Run python -I -S -B check_direct.py.
Optional argument is the accompanying check_selection.py path for an exact comparison.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

def put(d,k,x):
    val=d.get(k,0)+x
    if val:d[k]=val
    else:d.pop(k,None)

class P:
    """Sparse commutative polynomial, with indeterminates named by strings."""
    def __init__(self,x=0):
        if isinstance(x,P):self.t=x.t
        elif isinstance(x,str):self.t={(x,):Q(1)}
        elif type(x)is dict:self.t=x
        elif isinstance(x,(int,Q)):self.t={():Q(x)} if x else {}
        else:raise TypeError(x)
    def __add__(self,y):
        d=dict(self.t)
        for k,x in P(y).t.items():put(d,k,x)
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({k:-x for k,x in self.t.items()})
    def __sub__(self,y):return self+(-P(y))
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        d={}
        for i,u in self.t.items():
            for j,v in P(y).t.items():put(d,tuple(sorted(i+j)),u*v)
        return P(d)
    __rmul__=__mul__
    def __pow__(self,n):
        if not n:return P(1)
        return self*(self**(n-1))
    def __truediv__(self,y):return self*Q(1,y)
    def __eq__(self,y):return self.t==P(y).t
    def __repr__(self):return str(self.t)

import sys, runpy
from math import prod
from hashlib import sha256
from pathlib import Path
C=Q(16,27)
t,u,v,k,s,d,a=map(P,('t','u','v','k','s','d','a'))
def tensor(poly,degree):
    names=('t','u','v')[:len(degree)]
    assert all(set(j)<=set(names) for j in poly.t)
    assert all(max(m.count(x)for m in poly.t)<=n for x,n in zip(names,degree))
    return {i:sum(c*prod(Q(comb(q,m.count(z)),comb(n,m.count(z)))for z,q,n in zip(names,i,degree,strict=True))
                  for m,c in poly.t.items())for i in product(*(range(n+1)for n in degree))}
assert (3*k-4)**2*(3*k+2)/54==C-k*k*(2-k)/2
assert C==2*Q(1,8)/Q(3,4)**3
assert (1-a)-(3-k)*(k-1)==(k-2)**2-a
assert Q(53,72)==Q(7,3)/3-Q(1,24)
assert Q(9,16)<(3*Q(53,72)**2+Q(53,72))/4
# Pointwise degree identity, cleared denominators.
assert d*d*(k-s)**2==s*s*(k-d)*(k-s)+s*(2*k-s)*(d-s)*(k-d)+k*k*(d-s)**2
r={}
for j in range(4):
    x=1+(j+t)/4
    r[f'3_{j}']=tensor(C-x*(x-1)*(2-x)-x*(x-1)**2/4,(3,))
    r[f'4_{j}']=tensor(C-2*x**2*(2-x)*Q(49,256)-x*(x-1)**2/4,(3,))
for j,(lo,hi)in enumerate([(Q(7,3),Q(11,4)),(Q(11,4),Q(3))]):
    x=lo+t*(hi-lo)
    y=x/3-Q(1,24) if j==0 else P(1)
    r[f'5_{j}']=tensor(C-(1-(x-1)**2/4)*y-x*(x-1)**2/24,(3,))
x=(28+5*t)/12
y0=x/3-Q(1,24)
y=y0+(1-y0)*u
z0=(3*y*y+y)/4
z=z0+(1-z0)*v
D=y*y+(y-z)/3
m=x*y/2
L=x-1
n=x-z
split=(1-z)*n*D+((1-z)**2+(3-x)*L**2)*(m-D)
assert split==m*n**2-L*n*(2*m-D)+(4-x)*L**2*(m-D)
r['6']=tensor((C-L*(x-2)**2/4)*n*n-2*split,(7,5,2))
mesh=[C,Q(2,3),Q(5,6),Q(1)]
for j,(lo,hi)in enumerate(zip(mesh,mesh[1:])):
    x=lo+(hi-lo)*t
    b=5-3*x if j==0 else P(3)
    r[f'9_{j}']=tensor((C-x)*(3-2*x)*b*b+4*x**3*(3-2*x)-4*(4-3*x)*x*(1-x)**2,(4,))
assert all(min(v.values())>0 for v in r.values())and sum(map(len,r.values()))==199
expected=("2341/6912 107/864 127/6912 1/108 27527/221184 1885/27648 "
          "5533/110592 11813/221184 1/144 101/13824 1072051/50331648 "
          "22/81 11/324 19/324").split()
assert [str(min(r[k].values()))for k in sorted(r)]==expected
compare=None
if len(sys.argv)>1:
    path=Path(sys.argv[1])
    compare=sha256(path.read_bytes()).hexdigest()
    reference=runpy.run_path(str(path))['compute']()
    assert reference==r
print(json.dumps({'coefficients_verified':199,'interpolation_reader_sha256':compare,
                  'rational_coefficients':{k:[[list(i),str(c)]for i,c in t.items()]for k,t in r.items()}},
                 indent=1,sort_keys=True))

