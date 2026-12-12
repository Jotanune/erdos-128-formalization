"""Independent arithmetic checks of the maximum-cut and Petersen manuscripts.

Run python -I -S -B check_papers.py. No project imports, stored tables or
external packages. Every coefficient comparison uses rational arithmetic.
The order interval, measurable disintegrations, compactness arguments and
graph-to-formula steps require the written arguments.
"""
from fractions import Fraction as Q
from itertools import combinations as choose, permutations, product
from collections import Counter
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
    def root(self):
        # Reduce by 58 r^2 - 33 r + 4.
        d={}
        for k,x in self.t.items():
            if k.count('r')<2:put(d,k,x);continue
            base=list(k);base.remove('r')
            put(d,tuple(base),33*x/58)
            base.remove('r')
            put(d,tuple(base),-4*x/58)
        return P(d).root() if any(k.count('r')>1 for k in d) else P(d)

half=Q(1,2)
u,v,x,y,z,B,D,t,r,j=map(P,('u','v','x','y','z','B','D','t','r','j'))

def completion():
    a=x
    k=half-a
    l=k-z
    b=a+z
    d=k+l
    R=P('R')
    assert k*z+b*l/2==a*k/2+(Q(3,4)-2*a)*z-z*z/2
    raw=k*z+(k+b/2)*R-k*d/2+b*(l-R)/2+R*(l-R)+(l-R)**2/4
    claimed=a*k/2+(1-3*a)*z/2-3*z**2/16+z*(R-d/2)/4-3*(R-d/2)**2/4
    assert raw==claimed

def cut():
    b=Q(1,50)
    U=P('U')
    cost0=(t/2-U)/4-(1-u)**2*b
    cost1=(half-u)**2*t/2+(half-u)*U/2-(1-u)**2*b
    assert 4*((1-2*u)*cost0+cost1)==(1-u)*((1-2*u)*t-Q(4,25)*(1-u)**2)
    assert Q(4,25)*(1-u)**2-(1-2*u)*(2*u-Q(64,125))==(Q(2,5)-u)*(Q(42,25)-104*u/25)
    assert Q(4,25)*Q(17,25)**2>Q(1,5)*Q(9,25)
    a=P('a')
    rem=y*a-a*a-(y-D)*a/2-y*B/2+a*B
    assert rem-D*a/2==(y/2-a)*(a-B)
    assert rem-D*(y-a)/2==(a-y/2)*(D-a+B)
    d=Q(2,5)
    L=lambda U,b:a*((y+d)/2-a)-U-(y/2-5*j)*b
    assert L(a/5,a)==a*(5*j-a)
    assert L(j,a)==(a-5*j)*(Q(1,5)-a)
    assert L(j,d-a)==(a-Q(1,5))*(y-5*j-a)
    assert L((y-a)/5,d-a)==(d-a)*(a-y+5*j)
    phi=lambda y,t,D:y*(1-y-D)*t/2+2*D*y*y/25+16*y**3/625
    poly=lambda y,t,D:y*(Q(3,5)-D-2*(y-half)*(1-4*y/5))*t+(4*D/25+Q(8,125))*y*y+32*y**3/625-16*y**4/125
    c=4*y/25
    j0=2*y*y/25
    u0=j0-(y-half)*t
    cancel=lambda u,j:(y-D)*(t/2-u-j)/2+y*u+4*c*j-c*c*y
    internal=lambda u,j:(y-d)*(t/2-u-j)+2*(y-10*j)*u
    assert cancel(u,j)==phi(y,t,D)+(y+D)*(u-u0)/2+(7*y/50+D/2)*(j-j0)
    assert 2*cancel(u,j)+internal(u,j)==poly(y,t,D)+(2*y+d+D-20*j)*(u-u0)+(d+D-18*y/25-20*u0)*(j-j0)
    assert d+Q(9,25)-18*y/25-20*(j0-(y-half)/5)==(y-half)*(Q(62,25)-8*y/5)
    q=Q(201,4000);w=Q(1377,25000);m=Q(1243,5000)
    assert Q(32,125)+m/2==Q(3803,10000)>=Q(9,25)
    assert Q(32,125)+Q(36,125)/2==Q(2,5)
    assert 3*(Q(2,3)-d)*Q(16,225)>w>q
    assert q>Q(4973,100000)+(m/2-Q(3,50))/125
    assert w>Q(4973,100000)+(Q(1,4)-Q(3,50))/125
    s=P('s')
    yy=(s+3)/6
    polynomials=[3*phi(yy,Q(7,40),Q(8,25))-q,poly(yy,Q(1,5),d)-q,
                 poly(yy,m,Q(3803,10000))-w,poly(yy,Q(36,125),d)-w]
    ints=[[720000,1566,3078,4355,5461,6460],[1620000,243,1755,2763,3483,3971],
          [32400000000,59639004,65991321,58874838,45525555,29979472],[2025000,8343,7263,5223,2823,463]]
    margins=[]
    for f,(k,*row) in zip(polynomials,ints,strict=True):
        assert min(row)>0 and k*f==sum(c*comb(4,i)*s**i*(1-s)**(4-i) for i,c in enumerate(row))
        margins.append(str(Q(min(row),k)))
    return margins

def small_density():
    m=1-x-z
    C,U,V,W=map(P,('C','U','V','W'))
    L0=m*m*C+(m-half)*m*(U+V)+(m-half)**2*W-m*m/50
    L1=(half-x)*m*U+(half-x)**2*W-m*m/50
    L2=(half-z)*m*V+(half-z)**2*W-m*m/50
    F=lambda t,x,z:4*(1-x-z)*(1-x-z+2*x*z)-25*(1-2*z)*((1-2*x)**2+4*x*z)*t-50*(1-2*z)*(1-2*x-2*z)*x*z
    assert 100*((1-2*x)*(1-2*z)*L0+(1-2*z)*L1+2*z*L2)==-m*(F(2*(C+U+V+W),x,z)+50*(1-2*z)*(1-2*x-2*z)*(x*z-C-U))
    low=Q(7,40);high=Q(22,125)
    f=lambda s:58*s*s-33*s+4
    assert f(low)>0>f(high) and 116*high<33
    assert high-Q(4,25)<Q(1,50) and Q(1,4)-low==Q(3,40)
    a,b,c=(3736-18700*r)/841,(1316-4332*r)/29,(16+100*r)/29
    cases=[
        (F(r-u,r-u,r-u-v),[(17-50*r)*u+(124-348*r)*u*u+116*u**3,
            a+(3096-9592*r)*u/29+(-176+1200*r-400*u)*u*u,
            b-600*u*u+(-192+1200*r)*u,200*(r-u)]),
        (F(r,r+u,r-v),[c*u+(4-8*r)*u**2,
            a+((-214+2128*r)/29-92*u+200*u*r)*u,
            b+(192-800*r-200*u)*u,200*(r+u)]),
        (F(r,r+u+v,r+u),[(-3272+21600*r)*u/841+(1646-6692*r)*u**2/29+(284-1200*r-400*u)*u**3,
            c+(446-2592*r)*u/29+(376-1200*r-600*u)*u*u,
            4-8*r+(92-200*r-200*u)*u,0])]
    def lower(poly):
        return min(sum(v*(1 if not ks else s)for ks,v in P(poly).t.items())for s in (low,high))
    # Positive Bernstein coefficients suffice. In every polynomial r occurs
    # only linearly, so it suffices to check both rational endpoints.
    minima=[]
    for k,(g,row) in enumerate(cases):
        assert (g-sum(v**i*a for i,a in enumerate(row))).root()==0
        width=Q(1,50) if not k else Q(3,40)
        for f0 in row:
            f0=P(f0)
            n=max((q.count('u') for q in f0.t),default=0)
            bern=[]
            for j0 in range(n+1):
                val=P()
                for ks,x0 in f0.t.items():
                    i=ks.count('u')
                    if i<=j0:
                        val+=x0*width**i*Q(comb(j0,i),comb(n,i))*r**ks.count('r')
                assert all(len(q)<2 for q in val.t)
                bern.append(lower(val))
            assert min(bern)>=0
            minima.append(str(min(bern)))
    return minima

def profile():
    a=P('a')
    h=half-x
    y=1-x
    n=y-a;s=half-a
    T,J=map(P,('T','J'))
    assert a*s*j-h*s*(j-J)+n*j*s-h*J*s==s*j/2
    assert a*s+n*n==(y+h)*s+h*h
    assert 2*T*(a*s+n*n)*x*x==T*y*x*s+8*T*h*h*(a-y/2)*s+8*T*h*h*(a-y/2)**2
    assert y*x+8*h*h*(h-y/2)==(1+4*h)*x*x
    assert y*T+(y*y-h*h)*4*y*T==4*y*y*T
    t=half-r
    I=(1-r)*t/2
    T=r*t/2
    assert I-T==4*(I+T)**2
    H=(t*(1+x)-x*x)/2
    assert x*I-T*y==(x-r)*t/2
    assert x*(I+x*h/2)-T==(x-r)*H
    assert (t*(1+r)-r*r)/2==(1-r-4*r*r)/4
    # Multiply the feasibility identity by x^3 to clear denominators.
    for eps in (P(),P('eps')):
        bb=8*(T-eps)*h*h
        a1=x*(I+eps)-(T-eps)*y
        a2=x*(I+eps+x*h/2)-(T-eps)
        rhs=(x-r)*(h*x**3*t/2-bb*x*x*(y+t)/2)+eps*(h*x**3-bb*x*x)
        assert (h*x**3-bb)*a1+bb*y*a2==rhs
    assert 4*Q(16,41)**2+Q(16,41)<1
    assert Q(3,8)**3>8*Q(3,128)*Q(1,8)
    L=P('L'); e=P('e');m=3*L-1
    assert (L-e)*(m+e)+e*(m/2+e)==m+(L-1)*(m-e/2)
    assert (L-e)*(m-2*e)+e*(m/2-e)+e*(1+m-e)==m+(L-1)*(m-e/2)
    assert (1+z)*(m-z)-m==z*(m-1-z)
    assert z*(m+1-z)-m==(z-1)*(m-z)
    # The unlabelled pattern in the family of examples.
    words=[w for w in product((0,1),repeat=3) if sum(w)%2==0]
    for i,j0 in choose(range(3),2):
        for s,t0 in product((0,1),repeat=2):
            assert sorted((w[i]==s)+(w[j0]==t0) for w in words)==[0,1,1,2]
    for signs in product((0,1),repeat=3):
        assert sorted(sum(q==p for q,p in zip(w,signs))for w in words)in ([0,2,2,2],[1,1,1,3])


def finite_petersen():
    symbols=range(5)
    V=frozenset(frozenset(k)for k in choose(symbols,2))
    E=[(i,j)for i,j in choose(V,2)if not i&j]
    N={k:frozenset(j for j in V if not k&j)for k in V}
    stars=[frozenset(j for j in V if s in j)for s in symbols]
    X=stars[0];Y=V-X
    assert len(V)==10 and len(E)==15
    assert all(len(N[k])==3 for k in V)
    assert all(len(N[k]|N[j])>=5 for k,j in choose(V,2))
    assert all(len(N[k]&N[j])==1 for k,j in choose(V,2) if k&j)
    def sets():return (frozenset(w)for n in range(11) for w in choose(V,n))
    def inside(U):return sum(i in U and j in U for i,j in E)
    cut={U:inside(U)+inside(V-U)for U in sets()}
    assert len(cut)==1024 and min(cut.values())==3
    opt={U for U,c in cut.items()if c==3}
    assert opt==set(stars)|{V-X for X in stars}
    assert min(len(a^b) for a,b in choose(opt,2))>=4
    for U in opt:
        assert all(len(N[k]&(V-U if k in U else U))>=2 for k in V)
    independent={U for U in sets()if inside(U)==0}
    assert all(any(U<=K for K in stars+list(N.values()))for U in independent)
    assert max(map(len,independent))==4
    sets5=[U for U in sets()if len(U)==5]
    assert len(sets5)==252 and min(map(inside,sets5))==2
    halves={}
    for star in stars:
        for i in V-star:
            H=star|{i}
            assert H not in halves and V-H not in halves
            halves[H]=2
            halves[V-H]=1
    assert len(halves)==60 and all(inside(H)==2 for H in halves)
    group=lambda H:(halves[H],len(H&X))
    cols=[(1,0),(1,2),(1,3),(2,1),(2,2),(2,4)]
    counts=Counter(map(group,halves))
    assert [counts[c]for c in cols]==[6,12,12,12,12,6]
    ell={}
    for H,t in halves.items():
        n={k:len(N[k]&H)for k in V}
        assert max(n[k]for k in H)==t==min(n[k]for k in V-H)
        ell[H]={k:max(0,t-a)for k,a in n.items()}
        assert sum(ell[H].values())==5*t-4
        c=cols.index(group(H))
        assert sum(ell[H][k]for k in X)==[0,0,1,1,2,6][c]
        assert sum(i in H and j in H and (i in X)!=(j in X)for i,j in E)==[0,2,2,1,2,2][c]
    bounds=[
        (Q(1,2),Q(0),None,Q(11,80)),
        (Q(83,160),-Q(1,40),Q(3,80),Q(7,160)),
        (Q(13,16),Q(9,40),-Q(1,60),Q(9,40)),
        (Q(149,160),None,Q(1,32),Q(19,40)),
        (Q(11,16),Q(11,240),Q(3,80),Q(47,240))]
    checks=[]
    for lam,K,m,weight in [(Q(0),Q(1,5),150,[24,48,48,12,12,6]),(Q(1,4),Q(29,80),40,[20,7,4,0,0,9])]:
        pi={H:Q(weight[cols.index(group(H))],m*counts[group(H)])for H in halves}
        expectation=lambda f:sum(p*f(H)for H,p in pi.items())
        assert sum(pi.values())==1 and min(pi.values())>=0
        for k in V:
            assert expectation(lambda H:ell[H][k])+lam*(k in Y)==K
            one=[H for H in halves if halves[H]==1 and ell[H][k]==1]
            assert len(one)==3 and min(pi[H]for H in one)>=Q(1,200)
        for k,l in E:
            assert expectation(lambda H:k in H and l in H)-lam*(k in Y and l in Y)>=Q(1,12)
        for k in V:
            for C in (X,Y):
                if k not in C and lam:continue
                q=N[k]
                assert expectation(lambda H:max(0,halves[H]-len(q&H)))+lam*len(C&q)==K
                assert all(expectation(lambda H:j in H and k in H)-lam*(j in C)>=Q(1,12)for j in q)
        if not lam:
            assert all(expectation(lambda H:max(0,halves[H]-len(q&H)))==Q(6,25)for q in stars)
            continue
        tests=[(X,Y,0)]+[(s,X,1)for s in stars[1:]]+[(s,Y,2)for s in stars[1:]]
        tests.extend((N[k],Y,3)for k in X)
        tests.extend((N[k],X,4)for k in Y)
        for J,C,index in tests:
            b=lambda H:int(5*halves[H]>2*len(H&J&C)+5*len((H&J)-C))
            const=expectation(lambda H:b(H)*halves[H])
            r={j:expectation(lambda H:b(H)*(j in H))-lam*(j in C) for j in J}
            lower=const-K-sum(max(0,t)for t in r.values())
            assert lower>Q(1,25)
            row=bounds[index]
            assert const==row[0] and lower==row[-1],(index,const,lower)
            assert all(r[j]==row[1 if j in X else 2]for j in J)
            checks.append(index)
    return dict(binary_cuts=len(cut),minimum_cuts=len(opt),independent=len(independent),
                five_sets=len(sets5),minimum_five=sum(inside(H)==2 for H in sets5),
                trial_sets=len(halves),support_groups=[checks.count(i)for i in range(5)],
                minimum_extra_price=str(min(x[-1] for x in bounds)))

def stability_margins():
    p=Q('0.1');e0=Q('1e-5');d0=Q('1e-8');tau=Q(1,25);m0=Q(1,2000000)
    E=e0+m0
    R0=10*e0+3*m0
    delta=Q(3,1000)
    eta=Q('2e-14')
    assert R0==Q(203,2000000)
    assert p-e0-tau>Q('0.0001') and p-e0-tau>(p+e0)/2
    assert 2*d0/tau==m0 and Q('0.0001')**2==d0
    mg={}
    def test(name,m):
        assert type(m)is Q and m>0,(name,m)
        mg[name]=str(m)
    test('star probability',3+Q(1,500)-(3*(p+E)**2+d0+2*m0)/(p-E)**2)
    test('minority recolouring',p-3*E-tau-2*m0-Q(1,500))
    test('coefficient stability',Q(1,200)-2*delta/3)
    test('pointwise margin',min(p/25,(tau-3*e0-m0)/12)-(10*Q('0.0001')+m0+R0)-7*p*delta)
    test('repair capacity',p-E-R0/2)
    test('mixed error',6-Q(1,2)/(p-E))
    test('linear R',p*delta-R0-Q(1,6000))
    test('linear D',Q(1,12)-5*delta-6*R0-Q(1,15))
    I=Q('0.03')+eta;T=Q('0.02')-eta
    test('cut lower x',4*Q('0.625')**2*T-I)
    test('cut upper x',2*T-I)
    test('cut parameter branch',35*(1-4*Q('0.4')*Q('0.125')*(Q('0.625')+p)/Q('0.375'))*p/2-1)
    xmin=Q('0.4')-35*eta;xmax=Q('0.4')+150*eta
    ymin,ymax=1-xmax,1-xmin
    hmin,hmax=half-xmax,half-xmin
    test('bound e',5-(Q('0.35')+1+Q('0.5'))/Q('0.375'))
    test('lower B',8*T*hmin**2/xmax**2-Q('0.0099'))
    test('upper B',Q('0.0101')-8*Q('0.02')*hmax**2/xmin**2)
    test('xh-B',xmin*hmin-Q('0.0101')-Q('0.029'))
    test('lower d',110-5*ymax/Q('0.029'))
    test('upper D',520-5/Q('0.0099'))
    test('lower j',23-150/(20*xmin)-ymax/xmin-110*Q('0.0101'))
    test('small side slack',Q('6.2')-5-110*Q('0.0101'))
    test('traces lower p',160-Q('6.2')/(xmin*hmin))
    test('upper a',Q('0.301')-ymax/2-520*eta)
    test('small traces',6400-630/(ymin/2-Q('0.2')))
    test('J',35-(ymax/2+110*eta)/hmin*(5+Q('0.02')*hmax*110/((xmin/2-520*eta)*xmin/2)))
    test('cross trace',Q('0.85')-hmax/(xmin*(ymin/2-520*eta)))
    test('column variance',350-260-80*ymax-Q('0.85')*35)
    test('trace excess',620-520-160*ymax)
    test('quantile',Q('1.01')-hmax/(Q('0.2')-hmax))
    test('averaged absolute defect',2700-Q('3.02')*(620+Q('0.85')*35)-160*Q('0.301')-640)
    test('P prime',171-5/hmin-48/xmin)
    test('mean withdrawal',64-5*(Q('0.301')/hmin-1)-Q('0.04')*520/xmin)
    test('upper degree loss',360-Q('1.01')*(64+35)-171*Q('0.301')-6400*I)
    test('degree deviation',10000-2*4300-2*ymax*150-2*23-p*150)
    test('approximate orthogonality',600-24-35-xmax*630/2-2300*xmax/4-xmax*520/2-Q(150,4))
    test('gamma',Q('0.334')-(1-(2*T-(4575+600)*eta)/Q('0.06')))
    test('bad mass',5000000-Q(10000)/Q('0.005')-Q(70)/Q('0.000025'))
    test('inner balls',Q('0.09')-5000000*eta-Q('0.089'))
    test('at most three',8*Q('0.089')-ymax)
    base=Q('0.92')**2*(1-5000000*eta/ymin)**2
    test('at least three',base/2-Q('0.334'))
    test('centre separation',base/3+2*(Q('0.178')/ymax)**2*Q('0.68')**2-Q('0.334'))
    test('residual mass',140000-Q(13500)/(p-5000000*eta))
    test('residual contacts',3501-3500-5000000*140000*eta)
    test('deficit',172000-Q(10000+3501+1750)/Q('0.089'))
    test('opposite edge defects',5350-3501-1750-p*150-23-350000**2*eta)
    test('column representatives',183000-Q(3*5420)/Q('0.089'))
    test('model crossing',74000-xmax*(183000+630))
    test('sign masses',870000-xmax*(183000+8000)/Q('0.089'))
    test('opposite word',4200000*p-(p*(75+870000)+350000*xmax/2+74000+24+1750+Q(350000+75,2)+1))
    test('dominant sign',(xmin-(8*4200000+1740000)*eta)/4-435000*eta)
    test('dominant sizes',14000000-(Q(150+8*4200000+1740000,4)+435000+4200000))
    test('local mass errors',e0-14000000*eta)
    test('local edge errors',d0-80000*eta)
    test('local reassignment',m0-21000000*eta)
    return mg

if __name__=='__main__':
    completion();cut_margins=cut();chart=small_density();profile()
    finite=finite_petersen()
    margins=stability_margins()
    result=dict(cut_minimum_bernstein=cut_margins,low_density_chart_lower_bounds=chart,
                profile=finite,stability_checks=len(margins),strict_margins=margins)
    print(json.dumps(result,sort_keys=True,indent=2))

