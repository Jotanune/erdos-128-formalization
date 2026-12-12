"""Independent exact checks for the paper on the bipartisation profile.
No private inputs, optimizers or symbolic algebra packages are required.
The graphon arguments are in the paper. These tests are arithmetic corroboration.
"""
import json, re
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O.")
half=Q(1,2)
g=tuple(Q(i,31) for i in range(1,11))
# All displayed identities below have degree < 10 in each separate variable
# after cancellation or multiplication by the displayed denominators.
for x,r,a in product(g,repeat=3):
    y,h=1-x,half-x
    t=half-r
    n,s=y-a,half-a
    T,I=r*t/2,(1-r)*t/2
    assert I-T==t*t and I+T==t/2
    S,B=T*y/x,8*T*h*h/x**2
    G=(a*s+n*n)/s
    assert G==y+h+h*h/s
    assert 2*T*G==S+B*(a-y/2)+B*(a-y/2)**2/s
    assert S+B*(h-y/2)==T*(1+4*h)
    assert y*T+(y-h*h/y)*4*y*y*T==4*y*y*T
    for j,J in [(Q(0),Q(1)),(Q(1),Q(0))]:
        assert a*s*(j-h*(j-J)/a)+n**2*(j*s/n-h*J*s/n**2)==s*j/2
        assert y*T+y*j-h*(j-T*n/s)==T*G+j/2
        assert j-T*n/s==j-S-T*h*(a-y/2)/(s*x/2)
        assert (j-T)/h-h==(j-S)/h+2*(T-x*h/2)/x
        assert a*(j-T)/h-j+J==(j-S)*(a/h-1)+(2*T/x)*(a-y/2)+J
    e=I+x*h/2-T/x
    H=(t*(1+x)-x*x)/2
    assert x*(I-S)==(x-r)*t/2 and x*e==(x-r)*H
    assert (h*x-B)*(I-S)+B*y*e==(x-r)/x*h*t/2*(x-4*r*h*(y+t))
    shift=a
    I+=shift
    T-=shift
    S=T*y/x
    B=8*T*h*h/x**2
    e=I+x*h/2-T/x
    assert x*(I-S)==(x-r)*t/2+shift and x*e==(x-r)*H+(1+x)*shift
    assert (h*x-B)*(I-S)+B*y*e==(x-r)/x*(h*x*t/2-B*x*x*(y+t)/2)+shift*(h-B*x)
    L=(1-r)/(6*t)
    m=3*L-1
    assert 2*m==r/t and 2*m+1==1/(2*t)
    z=a
    bill=m+(L-1)*(m-z/2)
    assert bill==(L-z)*(m+z)+z*(m/2+z)
    assert bill==(L-z)*(m-2*z)+z*(m/2-z)+z*(1+m-z)
# Hamming multiplicities and pricing on the two halves of the occupation box.
words=[w for w in product((0,1),repeat=3) if sum(w)%2==0]
patterns=Counter()
for k in (2,3):
    for coordinates in combinations(range(3),k):
        for choices in product((0,1),repeat=k):
            mult=tuple(sorted(sum(w[i]==s for i,s in zip(coordinates,choices))for w in words))
            if k==2:assert mult==(0,1,1,2)
            else:assert mult in ((0,2,2,2),(1,1,1,3))
            patterns[mult]+=1
            # Normalize each capacity to one. The slicing hyperplane has
            # integral sum two, so all vertices remain integral.
            for occ in product((0,1),repeat=4):
                z=sum(occ)
                price=sum(u*v for u,v in zip(occ,mult))
                if k==2:assert price>=z-1
                elif z<=2:assert price>=2*z-2
                else: assert price>=z
# The Petersen graph represented by bit masks.
types=tuple((1<<i)+(1<<j) for i,j in combinations(range(5),2))
P=frozenset(types)
edges=[(i,j)for i,j in combinations(types,2)if not i&j]
N={i:frozenset(j for j in P if not i&j)for i in P}
stars=[frozenset(i for i in P if i&(1<<a))for a in range(5)]
X=stars[0];Y=P-X
def inside(S):return [(i,j)for i,j in edges if i in S and j in S]
def subsets(T):
    for k in range(len(T)+1):
        for J in combinations(T,k):yield frozenset(J)
hist=Counter()
mins=set()
for U in subsets(P):
    value=len(inside(U))+len(inside(P-U))
    assert value>=3
    if value==3:mins.add(U)
    if not inside(U):assert any(U<=J for J in stars+list(N.values()))
    if len(U)==5:assert len(inside(U))>=2
    hist[value]+=1
assert mins==set(stars+[P-S for S in stars]) and sum(hist.values())==1024
assert min(len(U^T)for U,T in combinations(mins,2))==4
assert min(len(N[i]|N[j])for i,j in combinations(P,2))==5
# Construct the two laws directly by threshold and intersection size.
groups=[]
deficits={}
for star in stars:
    for j in P-star:
        for H,t in [(star|{j},2),(P-(star|{j}),1)]:
            nh={i:len(N[i]&H)for i in P}
            assert max(nh[i]for i in H)==min(nh[i]for i in P-H)==t
            assert len(inside(H))==2
            deficits[H]={i:max(0,t-nh[i])for i in P}
            assert sum(deficits[H].values())==5*t-4
            groups.append((H,t,len(H&X)))
assert len(groups)==len(deficits)==60
columns=[(1,0),(1,2),(1,3),(2,1),(2,2),(2,4)]
num=[6,12,12,12,12,6]
ellX=[0,0,1,1,2,6]
cross=[0,2,2,1,2,2]
for pos,(t,j) in enumerate(columns):
    group=[H for H,T,J in groups if (T,J)==(t,j)]
    assert len(group)==num[pos]
    for H in group:
        assert sum(deficits[H][i]for i in X)==ellX[pos]
        assert sum((i in X)!=(l in X)for i,l in inside(H))==cross[pos]
laws=[(Q(0),Q(1,5),[24,48,48,12,12,6],150),(Q(1,4),Q(29,80),[20,7,4,0,0,9],40)]
rows={}
for lam,K,masses,den in laws:
    def probability(t,j):
        k=columns.index((t,j))
        return Q(masses[k],den*num[k])
    assert sum(probability(t,j) for H,t,j in groups)==1
    def expectation(fn):return sum(probability(t,j)*fn(H,t)for H,t,j in groups)
    for i in P:
        assert expectation(lambda H,t:deficits[H][i])+lam*(i in Y)==K
        adjusted=[probability(t,j) for H,t,j in groups if t==1 and deficits[H][i]]
        assert len(adjusted)==3 and min(adjusted)>=Q(1,200)
    for i,l in edges:
        assert expectation(lambda H,t:i in H and l in H)-lam*(i in Y and l in Y)>=Q(1,12)
    if not lam:
        for J in stars:assert expectation(lambda H,t:max(t-len(H&J),0))==Q(6,25)
        continue
    for J in stars+list(N.values()):
        for C in (X,Y):
            if J in N.values():
                k=next(k for k in P if N[k]==J)
                if k in C:continue
            if C==J==X:continue
            def mask(H,t):return 5*t>2*len(H&J&C)+5*len((H&J)-C)
            c=expectation(lambda H,t:mask(H,t)*t)
            prices={j:expectation(lambda H,t:mask(H,t)*(j in H))-lam*(j in C) for j in J}
            lower=c-K-sum(max(0,z)for z in prices.values())
            assert lower>=Q(1,25)
            def value(S):
                v={prices[j]for j in J&S}
                assert len(v)<=1
                return str(next(iter(v))) if v else '--'
            key=('star-X' if J==X else 'other-star' if J in stars else 'neighbourhood')+('-X' if C==X else '-Y')
            entry=[str(c),value(X),value(Y),str(lower)]
            if key in rows:assert rows[key]==entry
            rows[key]=entry
assert rows=={
 'star-X-Y':['1/2','0','--','11/80'],
 'other-star-X':['83/160','-1/40','3/80','7/160'],
 'other-star-Y':['13/16','9/40','-1/60','9/40'],
 'neighbourhood-Y':['149/160','--','1/32','19/40'],
 'neighbourhood-X':['11/16','11/240','3/80','47/240']}

# Local and perturbative quantitative steps, with slightly coarsened envelopes.
margins={}
def ge(label,left,right,strict=True):
    gap=Q(left)-Q(right)
    assert gap>0 or not strict and gap==0,(label,left,right)
    assert label not in margins
    margins[label]=str(gap)
p=Q('0.1');d0=Q(1,10**8);e0=Q(1,10**5);tau=Q(1,25)
m=Q(1,2000000);E=e0+m;R=10*e0+3*m;delta=Q(3,1000)
assert R==Q(203,2000000)
ge('neighbour mass',p-e0-tau,Q(1,10000))
ge('nonedge',p-e0,2*tau)
ge('assignment',m,2*d0/tau,False)
ge('expected cut',3+Q(1,500),(3*(p+E)**2+d0+2*m)/(p-E)**2)
ge('majority',1-Q(10,500),Q(1,500))
ge('recolour',p-3*E-tau-2*m,Q(1,500))
ge('perturbed probabilities',Q(1,200),2*delta/3)
ge('new point',min(p/25,(tau-3*e0-m)/12),Q(10,10**4)+m+R+7*p*delta)
ge('class capacity',p-E,R/2)
ge('restoration D',6,1/(2*(p-E)))
ge('restoration R',1,(1+Q(1,4))/4+Q(1,2))
ge('linear loss',p*delta-R,Q(1,6000))
ge('missing links',Q(1,12)-5*delta-6*R,Q(1,15))
# All eps in (0,eta] are covered. Bracketed endpoints below are deliberately wider.
eta=Q(2,10**14)
I=Q('0.03')+eta;T=Q('0.02')-eta
ge('small side',4*Q('0.625')**2*T,I)
ge('half side',2*T,I)
ge('slope',Q(3,8)**3,Q(3,128))
ge('r star',Q(1),4*Q(16,41)**2+Q(16,41))
ge('trace determinant',Q(3,8),2*Q(1,8)*Q(6,8))
ge('x left',35,2*Q('0.4')/Q('0.1')/(Q('0.375')-4*Q('0.4')*Q('0.125')*Q('0.725')))
ge('x right',150,Q('1.5')/Q('0.01'),False)
x,X=Q('0.399999'),Q('0.400001')
y,Y=1-X,1-x
h,H=half-X,half-x
ge('x envelope',Q(1,10**6),150*eta)
ge('e',5,(Q('0.35')+1+X)/x)
B=Q('0.0101')
b=Q('0.0099')
ge('slope upper',B,8*Q('0.02')*H*H/(x*x))
ge('slope lower',8*T*h*h/(X*X),b)
ge('factor h x - B',h*x-B,Q('0.029'))
ge('d',110,5*Y/Q('0.029'))
ge('D',520,5/b)
ge('j',23,(Q(150,20)+Y)/x+110*B)
ge('q',24,23+1,False)
ge('q residual',Q('6.2'),5+110*B)
ge('p',160,Q('6.2')/(x*h))
ge('largest trace',Q('0.301'),Y/2+520*eta)
ge('mean trace',1150,2*520+110,False)
ge('small trace',6400,630/(y/2-Q('0.2')))
ge('J',35,(Y/2+110*eta)/h*(5+Q('0.02')*H*110/((x/2-520*eta)*x/2)))
ge('g cost',Q('0.85'),H/(x*(y/2-520*eta)))
ge('variance',350,260+160*Y/2+Q('0.85')*35)
ge('g slack',620,520+160*Y)
ge('quantile',Q('1.01'),H/(Q('0.2')-H))
ge('column trace',2700,Q('3.02')*(620+Q('0.85')*35)+160*Q('0.301')+640)
ge('column L1',7000,2*(2700+350))
ge('support L1',8000,7000+630)
ge('withdrawal slope',171,5/h+2*24/x)
ge('withdrawal integral',64,5*(Q('0.301')/h-1)+2*Q('0.02')*520/x)
ge('withdrawal trace',360,Q('1.01')*(64+35)+171*Q('0.301')+6400*I)
ge('degree excess',4300,4*360+half*16*350)
ge('degree L1',10000,2*4300+150*(Y+Q('0.1'))+46+150*Y)
ge('imbalance',9150,1150+8000,False)
ge('mean internal',600,24+35+X*(Q(520+630,2)+Q(2300,4))+Q(150,4))
gamma=Q('0.334')
ge('correlation',gamma,Q(1,3)+eta*(600+2+Q(9150,2))/Q('0.06'))
bad=5000000;lo=Q('0.089')
ge('bad set',bad,10000/Q('0.005')+70/Q('0.000025'))
ge('inner balls',Q('0.095')-Q('0.000025')/Q('0.005'),lo+bad*eta)
ge('packing',8*lo,Y)
core=Q('0.92')**2*(1-bad*eta/y)**2
ge('three pairs',core/2,gamma)
ge('centres',core/3+2*(2*lo/Y)**2*Q('0.68')**2,gamma)
ge('remaining mass',140000,13500/(Q('0.1')-bad*eta))
ge('remaining degree',3501,3500+140000*bad*eta)
ge('incompatible contacts',1750,70/Q('0.04'),False)
ge('six deficits',172000,(10000+3501+1750)/lo)
ge('six absolute deviations',350000,2*172000+150)
ge('missing pairs',5350,15+350000**2*eta+23+3501+1750)
ge('orientation',183000,3*(5350+70)/lo)
ge('crossing error',74000,X*(183000+630))
ge('word bias',870000,X*(183000+8000)/lo)
ge('smaller words',4200000,10*(1+24+1750+74000+350000*X/2+Q(870000+75,10)+Q(350075,2)))
ge('larger words',14000000,Q(8*4200000+1740000+150,4)+435000+4200000)
ge('sign choice',x,eta*(8*4200000+2*1740000))
ge('omitted',17000000,4*4200000+140000)
ge('missing',80000,5350+74000)
ge('class sizes',e0,14000000*eta)
ge('initial missing',d0,80000*eta)
ge('reassignment',m,(17000000+50*80000)*eta)
# Optional cross-check against the two source documents when co-located.
folder=Path(__file__).resolve().parent
compared=[]
for src in sorted(folder.glob('papers/petersen_profile/*/petersen_profile_*.tex')):
    data=src.read_text(encoding="utf-8")
    stripped=re.sub(r'[$\s]','',data)
    for row in (num,ellX,cross,laws[0][2],laws[1][2],*rows.values()):
        assert '&'+'&'.join(map(str,row))+r'\\' in stripped,row
    compared.append(src.name)
print(json.dumps(dict(arithmetic='Fraction',scope='Algebra, local prices and quantitative margins only',
   petersen_colourings=hist,profiles=60,price_rows=rows,word_patterns={str(k):v for k,v in patterns.items()},
   checks=len(margins),bounds_minus_cost=margins,table_compared_with=compared),indent=2))

