"""Independent, rational audit of the displays on maximum cuts and sparse halves.
Only Python's standard library is needed. No optimizer, floating point or network.
This verifies scalar identities and the listed integer tables, not graph arguments.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import json,re,hashlib
if not __debug__: raise RuntimeError("Run without -O.")
half=Q(1,2)
grid=tuple(map(Q,range(5)))
def phi(y,t,d):return y*(1-y-d)*t/2+2*d*y*y/25+16*y**3/625
def mixed(y,t,d):
    return y*(Q(3,5)-d-2*(y-half)*(1-4*y/5))*t+(4*d/25+Q(8,125))*y*y+32*y**3/625-16*y**4/125

# The largest degree of each free coordinate in all identities tested is at most four.
# Five distinct rational evaluations per coordinate suffice by interpolation.
for a,y,j in product(grid,repeat=3):
    cap=Q(2,5)
    k=y/2-5*j
    def loss(U,b):return a*((y+cap)/2-a)-U-k*b
    assert loss(a/5,a)==a*(5*j-a)
    assert loss(j,a)==(a-5*j)*(Q(1,5)-a)
    assert loss(j,cap-a)==(a-Q(1,5))*(y-5*j-a)
    assert loss((y-a)/5,cap-a)==(cap-a)*(a-y+5*j)
    b,d=y,j
    assert Q(4,25)*(1-d)**2-(1-2*d)*(2*d-Q(64,125))==(cap-d)*(42-104*d)/25
    alpha,z,R=a,y,j
    m=alpha+z
    k=half-alpha
    ell=k-z
    d=k+ell
    assert k*z+m*ell/2==alpha*k/2+(Q(3,4)-2*alpha)*z-z*z/2
    assert k*z+(k+m/2)*R-k*d/2+m*(ell-R)/2+R*(ell-R)+(ell-R)**2/4==alpha*k/2+(1-3*alpha)*z/2-3*z**2/16+(R-d/2)*z/4-3*(R-d/2)**2/4
for a,y,b,d in product(grid,repeat=4):
    def residual(U):return y*a-a*a-U-(y-d)*a/2-y*b/2+a*b
    assert residual(d*a/2)==(y/2-a)*(a-b)
    assert residual(d*(y-a)/2)==(a-y/2)*(d-a+b)
    t,j=a,b
    u0=2*y*y/25-(y-half)*t
    j0=2*y*y/25
    c=4*y/25
    def cancel(u,j):return (y-d)*(t/2-u-j)/2+y*u+4*c*j-c*c*y
    def prices(u,j):return 2*cancel(u,j)+(y-Q(2,5))*(t/2-u-j)+2*(y-10*j)*u
    assert cancel(u0,j0)==phi(y,t,d)
    assert prices(u0,j0)==mixed(y,t,d)
    assert prices(1,j)-prices(0,j)==2*y+Q(2,5)+d-20*j
    assert prices(u0,1)-prices(u0,0)==Q(2,5)+d-18*y/25-20*u0
    assert Q(2,5)+Q(9,25)-18*y/25-20*(2*y*y/25-(y-half)/5)==(y-half)*(Q(62,25)-8*y/5)
basic=Q(201,4000);high=Q(1377,25000);paid=Q(4973,100000)
assert 3*(Q(2,3)-Q(2,5))*Q(16,225)>high
assert basic>paid+Q(643,10000)/125 and high>paid+(Q(1,4)-Q(3,50))/125
assert Q(1243,10000)-Q(3,50)==Q(643,10000)
assert Q(32,125)+Q(1243,10000)==Q(3803,10000)
def Fs(s):
    y=(s+3)/6
    return (3*phi(y,Q(7,40),Q(8,25))-basic,
            mixed(y,Q(1,5),Q(2,5))-basic,
            mixed(y,Q(1243,5000),Q(3803,10000))-high,
            mixed(y,Q(36,125),Q(2,5))-high)
table=[]
for a,m in enumerate((720000,1620000,32400000000,2025000)):
    # Recover Bernstein coefficients by evaluating at s=t/(1+t), t>=0
    # and performing ordinary Vandermonde elimination on the degree-four polynomial.
    matrix=[[Q(t)**j*comb(4,j) for j in range(5)]+[m*(1+t)**4*Fs(t/(1+t))[a]] for t in grid]
    for j in range(5):
        row=matrix[j]
        matrix[j]=[z/row[j] for z in row]
        for k,r in enumerate(matrix):
            if k!=j:matrix[k]=[x-r[j]*y for x,y in zip(r,matrix[j])]
    bb=[r[-1] for r in matrix]
    assert all(v.denominator==1 and v>0 for v in bb)
    assert all(m*Fs(s)[a]==sum(bb[j]*comb(4,j)*s**j*(1-s)**(4-j) for j in range(5)) for s in grid)
    table.append([m]+list(map(int,bb)))
# Quotient field with R^2 = (33R-4)/58.
class Root:
    def __init__(self,a,b=0):self.a=Q(a);self.b=Q(b)
    def __neg__(self):return Root(-self.a,-self.b)
    def __add__(self,q):
        y=lift(q)
        return Root(self.a+y.a,self.b+y.b)
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return (-self)+q
    def __mul__(self,q):
        y=lift(q)
        return Root(self.a*y.a-4*self.b*y.b/58,self.a*y.b+self.b*y.a+33*self.b*y.b/58)
    __radd__=__add__
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:raise ValueError(n)
        return Root(1) if not n else self*self**(n-1)
    def __truediv__(self,q):return self*(Q(1)/q)
    def __eq__(self,q):return (self-lift(q)).a==(self-lift(q)).b==0
def lift(t):return t if isinstance(t,Root) else Root(t)
def polynomial(t,x,z):
    m=1-x-z
    return 4*m*(m+2*x*z)-25*(1-2*z)*((1-2*x)**2+4*x*z)*t-50*(1-2*z)*(1-2*x-2*z)*x*z
for x,z in product(grid,repeat=2):
    # Entire residual affine in C,U,V,W. Five basis values including zero.
    for i in range(-1,4):
        C,U,V,W=[Q(j==i)for j in range(4)]
        m=1-x-z
        t=2*(C+U+V+W)
        L0=m*m*C+(m-half)*m*(U+V)+(m-half)**2*W-m*m/50
        L1=(half-x)*m*U+(half-x)**2*W-m*m/50
        L2=(half-z)*m*V+(half-z)**2*W-m*m/50
        assert 100*((1-2*x)*(1-2*z)*L0+(1-2*z)*L1+2*z*L2)==-m*(polynomial(t,x,z)+50*(1-2*z)*(1-2*x-2*z)*(x*z-C-U))
r=Root(0,1)
a,b,c=(3736-18700*r)/841,(1316-4332*r)/29,(16+100*r)/29
for u,v in product(grid,repeat=2):
    structures=[
        (r-u,r-u,r-u-v,[(17-50*r)*u+(124-348*r)*u**2+116*u**3,
         a+(3096-9592*r)*u/29+(-176+1200*r-400*u)*u**2,b-600*u**2+(-192+1200*r)*u,200*(r-u)]),
        (r,r+u,r-v,[c*u+(4-8*r)*u**2,a+((-214+2128*r)/29-92*u+200*u*r)*u,b+(192-800*r-200*u)*u,200*(r+u)]),
        (r,r+u+v,r+u,[(-3272+21600*r)*u/841+(1646-6692*r)*u**2/29+(284-1200*r-400*u)*u**3,
         c+(446-2592*r)*u/29+(376-1200*r-600*u)*u**2,4-8*r+(92-200*r-200*u)*u,0])]
    for t,x,z,A in structures:
        assert polynomial(t,x,z)==sum(v**j*coef for j,coef in enumerate(A))
low,upper=Q(7,40),Q(22,125)
assert 58*low**2-33*low+4>0>58*upper**2-33*upper+4
assert upper-Q(4,25)<=Q(1,50) and Q(1,4)-low<=Q(3,40)
e=Q(3,40)
assert all(x>0 for x in [
 3736-18700*upper,1316-4332*upper,16+100*low,17-50*upper,124-348*upper,3096-9592*upper,
 -176+1200*low-Q(400,50),(1316-4332*upper)/29-Q(600,50**2),-192+1200*low,low-Q(1,50),
 4-8*upper,(-214+2128*low)/29+(-92+200*low)*e,192-800*upper-200*e,
 -3272+21600*low,1646-6692*upper,284-1200*upper-400*e,446-2592*upper+11,
 (16+100*low-11*e)/29,376-1200*upper-600*e,92-200*upper-200*e])
folder=Path(__file__).resolve().parent
compared=[]
for path in sorted(folder.glob('papers/cut_height/*/cut_height_*.tex')):
    src=path.read_text(encoding="utf-8")
    rows=[list(map(int,part.split('&'))) for part in re.findall(r'^\$F_\d\$&([0-9&]+)',src,re.M)]
    assert rows==table
    compared.append(path.name)
print(json.dumps(dict(arithmetic='Fraction and Q[R]/(58R^2-33R+4)',degree_bound_per_variable=4,
                      all_scalar_identities=True,bernstein=table,table_compared_with=compared,
                      low_density_charts=3,scope='Polynomial identities and estimates. Graph arguments require the paper.'),indent=2))

