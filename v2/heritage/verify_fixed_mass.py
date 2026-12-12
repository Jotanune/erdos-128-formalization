"""Direct power-basis verification of the fixed-mass article.

No interpolation, external tables or polynomial packages are used.
Run with Python 3.10+ and assertions enabled.
"""
import os
for v in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[v]='1'
from fractions import Fraction as Q
from math import comb
from itertools import product
from functools import reduce
from operator import mul
import json
if not __debug__:raise SystemExit('Assertions required')
C=Q(16,27)
origin=(0,0,0)
def aspoly(q):
    if isinstance(q,P):return q
    return P({origin:Q(q)})
class P(dict):
    def __init__(self,terms):
        super().__init__((k,Q(v)) for k,v in terms.items()if v)
    def __add__(self,q):
        q=aspoly(q)
        d=dict(self)
        for k,r in q.items():d[k]=d.get(k,0)+r
        return P(d)
    __radd__=__add__
    def __neg__(self):
        return P({k:-v for k,v in self.items()})
    def __sub__(self,q):
        return self+(-q)
    def __rsub__(self,q):
        return (-self)+q
    def __mul__(self,q):
        d={}
        for i,x in self.items():
            for j,y in aspoly(q).items():
                a=tuple(u+v for u,v in zip(i,j))
                d[a]=d.get(a,0)+x*y
        return P(d)
    __rmul__=__mul__
    def __pow__(self,n):
        return reduce(mul,[self]*n,aspoly(1))
    def __truediv__(self,q):
        return self*(Q(1)/q)

t=P({(1,0,0):1})
u=P({(0,1,0):1})
v=P({(0,0,1):1})

def basis(p,dim):
    dims=dim+(0,)*(3-len(dim))
    assert all(all(i<=n for i,n in zip(k,dims))for k in p)
    ans=[]
    for ix in product(*(range(n+1)for n in dims)):
        ans.append(sum(a*reduce(mul,(Q(comb(i,j),comb(n,j))for i,j,n in zip(ix,k,dims)))for k,a in p.items()))
    return ans

def check(p,dim,expected):
    a=basis(p,dim)
    assert min(a)==Q(expected)>0,(min(a),expected)
    return dict(dim=dim,count=len(a),minimum=str(min(a)),positive=all(v>0 for v in a))

def cases():
    first=['2341/6912','107/864','127/6912','1/108']
    second=['27527/221184','1885/27648','5533/110592','11813/221184']
    ledger={k:[]for k in ('low-degree','transition','third','middle','bias')}
    for j in range(4):
        k=1+(j+t)/4
        f=k*(k-1)*(2-k)+k*(k-1)**2/4
        h=2*k**2*(2-k)*Q(49,256)+k*(k-1)**2/4
        ledger['low-degree'].append(check(C-f,(3,),first[j]))
        ledger['transition'].append(check(C-h,(3,),second[j]))
    assert C-t**2*(2-t)/2==(3*t-4)**2*(3*t+2)/54
    for j,(k,gap)in enumerate([((28+5*t)/12,'1/144'),((11+t)/4,'101/13824')]):
        s=k/3-Q(1,24) if j==0 else aspoly(1)
        T=(1-(k-1)**2/4)*s+k*(k-1)**2/24
        assert T==((3-k)**2/4+(3-k)*(k-1)/2)*s+k*(k-1)**2/24
        ledger['third'].append(check(C-T,(3,),gap))
    k=(28+5*t)/12
    s0=k/3-Q(1,24)
    s=s0+(1-s0)*u
    a0=(3*s**2+s)/4
    a=a0+(1-a0)*v
    D=s**2+(s-a)/3
    L=k-1
    n=k-a
    m=k*s/2
    R=2*((1-a)*n*D+((1-a)**2+(3-k)*L**2)*(m-D))+n**2*L*(k-2)**2/4
    assert R==2*(m*n**2-L*n*(2*m-D)+(4-k)*L**2*(m-D))+n**2*L*(k-2)**2/4
    ledger['middle'].append(check(C*n**2-R,(7,5,2),'1072051/50331648'))
    points=[C,Q(2,3),Q(5,6),Q(1)]
    for j,gap in enumerate(['22/81','11/324','19/324']):
        s=points[j]+t*(points[j+1]-points[j])
        lamden=5-3*s if j==0 else aspoly(3)
        p=(C-s)*(3-2*s)*lamden**2+4*(s**3*(3-2*s)-(4-3*s)*s*(1-s)**2)
        ledger['bias'].append(check(p,(4,),gap))
    k=t
    s=u
    d=v
    assert d**2*(k-s)**2==s**2*(k-s)*(k-d)+s*(2*k-s)*(d-s)*(k-d)+k**2*(d-s)**2
    assert sum(a['count'] for l in ledger.values() for a in l)==199
    return ledger

def two():
    r=t
    d=u
    F=v
    b=1+Q(15,2)*(d-r)
    W=1-2*d+2*d**2
    A=(4*r-1)*(1-2*d)+(8*r-1)*d**2
    B=-49+742*d-2249*d**2+2960*d**3-1600*d**4
    assert 480*W*(8*d**3-b*A)==(30*W*(4*r-1)+15*d**2-(60*d-7)*W)**2+(3*d-1)**2*B
    assert 16*((Q(1,2)-d)*(1-d)*F+((Q(1,2)-d)**2+Q(1,4))*(r/2-F))==(1-d)**2+A-8*d*F
    d=(1+4*t)/10
    p=-49+742*d-2249*d**2+2960*d**3-1600*d**4
    answer=list(map(str,basis(p,(4,))))
    assert answer==['551/100','4297/100','12473/300','769/20','119/4']
    return answer
print(json.dumps(dict(quota=cases(),two=two()),indent=2,sort_keys=True))

