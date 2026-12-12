#!/usr/bin/env python3
"""Independent exact reconstruction from the two mathematical data sets.

Run python -I -S -B independent.py PATH_TO_ANC. No code is loaded from anc.
The two inputs are the eight-position witness, including Gram factors, and
the separation example. The root catalogues are constructed here from zero.
"""
import gzip
import json
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, permutations, product, chain
from math import factorial as fac, lcm, comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
B=Q(1,50)
K=Q(479,5000)
M=Q(12723,5000)
R=Q(7751,40000)
ONE=Q(1)
HALF=Q(1,2)
n=8
N=410

def canonical_bytes(x):
    return json.dumps(x,separators=(',',':'),sort_keys=True).encode()

def fingerprint(x):
    return sha256(canonical_bytes(x)).hexdigest()

def load(root):
    p=root/'density7751.json.gz'
    s=root/'separation.json'
    c=json.loads(gzip.decompress(p.read_bytes()))
    e=json.loads(s.read_bytes())
    assert set(c)=={'b','l','R','policies','six_template_order','agg','fac'}
    assert set(c['fac'])=={'weights','factors'}
    assert all(type(u)==int and u>0 for u in c['fac']['weights'])
    assert len(c['agg'])==410 and c['fac']['weights'][0]==760510742
    assert len(c['policies'])==2289 and len(c['fac']['weights'])==2365
    assert len(c['fac']['factors'])==48
    assert tuple(Q(c[k]) for k in ('b','l','R'))==(B,8*B,R)
    assert sorted(c['six_template_order'])==list(range(38))
    assert set(e)=={'weights','b','R','row'}
    assert Q(e['b'])==B and Q(e['R'])==Q(969,5000)
    assert all(type(u)==int and u>=0 for u in e['weights'])
    assert len(e['weights'])==410 and sum(e['weights'])>0
    return c,e,{'files':{x.name:sha256(x.read_bytes()).hexdigest() for x in (p,s)},
         'primary_projection':fingerprint({k:v for k,v in c.items() if k!='six_template_order'})}

def rows(A,U):
    return tuple(sum(((A[u]>>v)&1)<<i for i,v in enumerate(U)) for u in U)

def rank(A,U):
    # Reversed Horner in upper-triangular order.
    z=0
    for a in range(len(U)-2,-1,-1):
        m=A[U[a]]
        for b in range(len(U)-1,a,-1):
            z=z*2+((m>>U[b])&1)
    return z

def reorder(groups):
    seeds=(permutations(groups[j]) for j in sorted(groups))
    return (tuple(chain.from_iterable(a)) for a in product(*seeds))

@lru_cache(None)
def label(A):
    deg=tuple(a.bit_count() for a in A)
    groups=defaultdict(list)
    for i,adj in enumerate(A):
        key=deg[i],tuple(sorted(deg[j] for j in range(len(A)) if (adj>>j)&1))
        groups[key].append(i)
    choices=[]
    best=1<<(len(A)**2+1)
    for U in reorder(groups):
        k=rank(A,U)
        if k<best:
            choices=[]
            best=k
        if k==best:
            choices.append(U)
    return best,tuple(choices)

@lru_cache(None)
def column(T,sig,bit):
    t=len(T)
    A=list(T)
    for j,u in enumerate(sig):
        A.append(u)
        for i in range(t):
            if (u>>i)&1:
                A[i]|=1<<(t+j)
    for a,(i,j) in enumerate(choose(range(t,len(A)),2)):
        if (bit>>a)&1:
            A[i]|=1<<j
            A[j]|=1<<i
    groups=defaultdict(list)
    for u,x in enumerate(sig):
        signed=tuple((x>>j)&1 for j in range(t))
        groups[(signed,A[u+t].bit_count())].append(u+t)
    return min(rank(A,tuple(range(t))+U) for U in reorder(groups))

def independent(A):
    return {s:i for i,s in enumerate(u for u in range(1<<len(A))
            if all(not A[v]&u for v in range(len(A)) if (u>>v)&1))}

def hosts():
    C=[{0:()}]
    for m in range(1,n+1):
        Y={}
        for A in C[m-1].values():
            for s in independent(A):
                H=tuple(x+(((s>>i)&1)<<(m-1)) for i,x in enumerate(A))+(s,)
                z,labs=label(H)
                if z not in Y:
                    Y[z]=rows(H,labs[0])
        C.append(dict(sorted(Y.items())))
    assert list(map(len,C))==[1,1,2,3,7,14,38,107,410]
    for A in C[8].values():
        assert all(not A[u]&A[v] for u,v in choose(range(n),2) if (A[u]>>v)&1)
    return C

class Index:
    """One prescribed template with its own extension and pricing ledger."""
    def __init__(self,T):
        self.T=T
        self.mask=independent(T)
        self.splits=defaultdict(Counter)
        self.uses=defaultdict(Counter)
        self.cols=set()
        self.cost=0
        self.densities=[Counter(),Counter()]
    def record(self,pair,a,b,hid,freq):
        self.cols.update((a,b))
        self.splits[min(a,b),max(a,b)][hid]+=freq
        self.cost+=freq
        if pair:
            self.uses[pair][hid]+=freq

def partition(C,t):
    # Select root *sets* first. List all their canonical relabellings,
    # including repetitions coming from graph automorphisms. Unlike a
    # direct injection search we can simultaneously count all other labels.
    d=(8-t)//2
    irr=fac(d)**2
    entries={j:Index(A) for j,A in C[t].items()}
    cases=[]
    for S in choose(range(8),t):
        F=tuple(x for x in range(8) if x not in S)
        cases.append((S,F,tuple((a,tuple(i for i in range(len(F)) if i not in a))
            for a in choose(range(len(F)),d))))
    for hid,A in enumerate(C[8].values()):
        weighted=0
        for S,F,pairs in cases:
            k,labs=label(rows(A,S))
            rec=entries[k]
            assert fac(t)%len(labs)==0
            weighted+=len(pairs)*irr*fac(t)
            if t==6:
                rec.densities[(A[F[0]]>>F[1])&1][hid]+=1
            bits={a:rank(A,tuple(F[x] for x in a)) for a,b in pairs}
            for p in labs:
                roots=tuple(S[j] for j in p)
                m=tuple(sum(((A[x]>>r)&1)<<v for v,r in enumerate(roots)) for x in F)
                assert all(x in rec.mask for x in m)
                cols={a:column(rec.T,tuple(m[x] for x in a),bits[a]) for a in bits}
                for a,b in pairs:
                    view=None
                    if t>=4:
                        left=tuple(sorted(rec.mask[m[i]] for i in a))
                        right=tuple(sorted(rec.mask[m[i]] for i in b))
                        if t==4:
                            view=(bits[a],)+left+right
                        else:
                            view=((A[F[0]]>>F[1])&1,)+tuple(sorted(left+right))
                    rec.record(view,cols[a],cols[b],hid,irr)
        assert weighted==fac(8)
    return list(entries.values())

def gram(tab,U):
    m=len(tab.cols)
    assert len(U)==m and all(len(r)==m and all(type(x)==int for x in r) for r in U)
    # Index after discovering columns as restrictions of the hosts.
    indexed={s:v for s,v in zip(sorted(tab.cols),zip(*U),strict=True)}
    totals=[0]*N
    for (a,b),c in tab.splits.items():
        p=sum(x*y for x,y in zip(indexed[a],indexed[b],strict=True))
        for h,f in c.items():
            totals[h]+=p*f
    return totals


class Charges:
    def __init__(self,row,ledger):
        assert len(row) in {7,8,11}
        _,X,z,alpha,kap,L,c,*extra=row
        count=len(ledger.mask)
        assert z==96 and len(X)==count
        y=[0]*count
        if not extra:
            extra=[[1]*count]
        if len(extra)==1:
            extra=extra+[y,y,'0']
        q,p,V,split=extra
        for seq in [q,p,V,X]:
            assert len(seq)==count and all(type(x)==int for x in seq)
        assert all(abs(x)+abs(v)<=z for x,v in zip(X,V))
        r=Q(split)
        assert 0<=r<=1
        self.r=r
        tariff=self.tariff=tuple(map(Q,(alpha,kap,L,c)))
        D=lcm(4,*(s.denominator for s in tariff))
        a,k,l,c=(int(D*z0) for z0 in tariff)
        self.den=2*D*z*z*r.denominator**2
        self.pair={}
        self.second={}
        for i in range(count):
            for j in range(i,count):
                x=X[i]*X[j]
                u=V[i]*V[j]
                v=V[i]*X[j]+X[i]*V[j]
                s=X[i]+X[j]
                y=V[i]+V[j]
                for bit in (0,1):
                    J=D*bit//4
                    h=z*(l*bit-k)
                    self.pair[bit,i,j]=(2*(z*z*(J-c)+(a+J)*x)+s*h,
                                         2*(a+J)*v+y*h,2*(J*max(0,u)+max(a,0)*u))
                self.second[i,j]=((q[i]*q[j]+p[i]*p[j])*r.denominator**2,
                                (p[i]*q[j]+p[j]*q[i])*r.denominator**2,
                                4*((r.denominator-r.numerator)**2*p[i]*p[j]+r.numerator**2*q[i]*q[j]))
    def general(self,ledger):
        h=[0]*N
        if len(ledger.T)==6:
            for v,D in ledger.uses.items():
                B=self.pair[v][0]
                for i,f in D.items():
                    h[i]+=B*f
        else:
            for (e,i,j,k,l),D in ledger.uses.items():
                b,c,h1=self.pair[e,i,j]
                s,t,u=self.second[k,l]
                z=b*s+c*t+h1*u
                for index,f in D.items():
                    h[index]+=z*f
        return h

def ceil_signed(numer,den):
    whole,rem=divmod(numer,den)
    q=whole+int(rem!=0)
    assert 0<=q*den-numer<den
    return q

class Receipt:
    def __init__(self,w):
        self.w=w
        self.i=0
        self.sums={s:[0]*N for s in (18,30)}
        self.rows=sha256()
        self.normal=sha256()
        self.pivots=[]
    def add(self,h,gram=False):
        if gram:
            scale=1
            base=fac(8)*10**20
        else:
            scale=self.w[self.i]
            bound=max(map(abs,h))
            assert bound>0
            self.normal.update(canonical_bytes(bound))
            base=bound*10**14
        assert len(h)==N
        self.rows.update(canonical_bytes(h))
        for s,out in self.sums.items():
            mult=scale*10**s
            for i,z in enumerate(h):
                out[i]+=ceil_signed(mult*z,base)
        self.i+=1

def lower_tests(c,E,total):
    six=[E[6][c['six_template_order'].index(i)] for i in range(38)]
    for j,L in enumerate(six):
        t,f=L.densities
        lower=[21*f[i]-4*t[i] for i in range(N)]
        upper=[7751*t[i]-(40000-7751)*f[i] for i in range(N)]
        if j==0:
            assert lower[0]==-112 and max(map(abs,lower))==147
            total.pivots=lower
        total.add(lower)
        total.add(upper)
    return six

def sign_checks(C,c,report):
    E={r:partition(C,r) for r in (0,2,4,6)}
    report['catalogue']=fingerprint(list(C[8]))
    report['patterns']={str(t):dict(positions=sum(l.cost for l in e),
                distinct_observations=sum(len(l.uses) for l in e),
                distinct_columns=sum(len(l.cols) for l in e),
                distinct_pairs=sum(len(l.splits) for l in e)) for t,e in E.items()}
    for t,book in E.items():
        assert all(len(l.cols)>0 for l in book)
        assert sum(l.cost*(fac(t)//len(label(l.T)[1])) for l in book)==N*fac(8)
    total=Receipt(c['fac']['weights'])
    six=lower_tests(c,E,total)
    tariffs=Counter()
    for row in c['policies']:
        books=six if len(row)==7 else E[4]
        j=row[0]
        assert type(j)==int and 0<=j<len(books)
        charge=Charges(row,books[j])
        tariffs[charge.tariff]+=1
        total.add(charge.general(books[j]))
    assert total.i==2365
    assert Counter(map(len,c['policies']))=={7:717,8:1153,11:419}
    assert len(tariffs)==334
    shapes=list(chain.from_iterable(E.values()))
    assert sum(len(l.cols) for l in shapes)==1690
    for U,entry in zip(c['fac']['factors'],shapes,strict=True):
        total.add(gram(entry,U),gram=True)
    assert total.i==2413
    assert total.sums[18]==c['agg'] and all(type(v)==int for v in c['agg'])
    for s,target in [(18,-419607095236),(30,-419607095666135867247439)]:
        out=total.sums[s]
        assert max(out)==target and out.index(target)==402 and out.count(target)==1
    assert c['fac']['weights'][0]-25510742==735000000
    old=[u-5*10**10*z for u,z in zip(total.sums[18],total.pivots)]
    assert old[0]==4981761850967
    report['witness']={'summands':total.i,'vectors':total.rows.hexdigest(),
             'normalizers':total.normal.hexdigest(),
             'upper':{str(k):dict(max=max(v),argmax=v.index(max(v)),sha256=fingerprint(v))
                              for k,v in total.sums.items()},
             'rejected':{'old_weight':25510742,'empty_host':old[0],
                 'total_nonnegative':sum(u>=0 for u in old),'sha256':fingerprint(old)}}
    return E,tariffs

def separate(example,ledger,report):
    w=example['weights']
    row=example['row']
    assert row[:7]==[0,[96,-96,-21]+[-96]*13,96,'1/25','4863/50000','1/2','985199/25000000']
    assert row[9]==[0,0,75]+[0]*13 and Q(row[-1])==Q(103,2000)
    assert ledger.T==(0,)*4
    charges=Charges(row,ledger)
    A=[[0]*16 for _ in range(16)]
    denominator=0
    for (e,i,j,k,l),D in ledger.uses.items():
        mass=sum(w[h]*freq for h,freq in D.items())
        bill=charges.pair[e,i,j][0]*mass
        A[k][l]+=bill
        A[l][k]+=bill
        denominator+=charges.second[k,l][0]//charges.r.denominator**2*mass
    assert denominator>0
    # Positivity of leading principal minors by fraction-free elimination.
    divisor=1
    minors=[]
    for i in range(16):
        pivot=A[i][i]
        assert pivot>0
        minors.append(pivot)
        for u,v in product(range(i+1,16),repeat=2):
            A[u][v],res=divmod(pivot*A[u][v]-A[u][i]*A[i][v],divisor)
            assert res==0
        divisor=pivot
    numer=sum(a*b for a,b in zip(w,charges.general(ledger)))
    q=Q(numer,charges.den*denominator)
    assert q==Q(-20963712639302789718332025459977,801746743122614395988705971200000000)
    assert q<Q(-26,10**6)
    report['separation']={'positive_minors':len(minors),'minor_sha256':fingerprint(minors),
                           'quotient':str(q),'weight_sum':sum(w)}
    return charges.tariff


def basis(n,t):
    return [comb(n,j)*t**j*(1-t)**(n-j) for j in range(n+1)]

@lru_cache(None)
def inverse(n):
    # Bernstein interpolation by rational Gauss-Jordan elimination.
    A=[basis(n,Q(j,n))+[Q(i==j) for i in range(n+1)] for j in range(n+1)]
    for i in range(n+1):
        a=A[i][i]
        assert a
        A[i]=[x/a for x in A[i]]
        for j in range(n+1):
            if i!=j:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    assert all(row[:n+1]==[int(i==j) for j in range(n+1)] for i,row in enumerate(A))
    return [r[n+1:] for r in A]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def bern(deg,a,b,g):
    v=[g(a+(b-a)*Q(i,deg)) for i in range(deg+1)]
    ans=tuple(dot(r,v) for r in inverse(deg))
    # Extra point not used for interpolation.
    t=Q(5,13)
    assert dot(ans,basis(deg,t))==g(a+(b-a)*t)
    return ans

def split(v):
    start=[]
    end=[]
    while v:
        start.append(v[0])
        end.append(v[-1])
        v=tuple((a+b)*HALF for a,b in zip(v,v[1:]))
    return tuple(start),tuple(reversed(end))

def certify(curves,strict=False,depth=0):
    assert depth<=48
    for v in curves:
        minval=min(v)
        if minval>0 or not strict and minval==0:
            return 1,depth,minval
    a,b=(certify(v,strict,depth+1) for v in zip(*(split(u) for u in curves)))
    return a[0]+b[0],max(a[1],b[1]),min(a[2],b[2])

def rectangular(joint,depth=0):
    assert depth<=48
    m=min(map(min,joint))
    if m>0:
        return 1,depth,m
    a,b=(rectangular(mat,depth+1) for mat in zip(*(split(row) for row in zip(*joint))))
    return a[0]+b[0],max(a[1],b[1]),min(a[2],b[2])

a,v,c=Q(8535,10**5),Q(11586,10**5),Q(1410,10**5)
def cubic(k):
    return B+(a+(v+c*k)*k)*k

def derivative(k):
    return a+2*v*k+3*c*k*k

def phi(s):
    return B*(HALF+s)/(HALF-s)

def degree(k):
    return 2*cubic(k)/(HALF+k)

def tangent(k):
    return derivative(k-degree(k))-2*degree(k)

def short(s):
    y=HALF+K
    d=2*B/(1-y)
    diff=d-s
    tau=d*(d-K)/(K*(1+d/(1-y)))
    g=d*s*(K-s)
    ell=s+(M*s+y/M)*HALF
    z=(1-y+s)*ell
    return (diff*z+g)**2+tau*diff*z*z-g*z*ell

def cross(k,u):
    y=HALF+k
    return y**3*(HALF-u)*((k-u)**2+tangent(k)*(k-u-degree(k))+phi(u)-cubic(k))

def scalar_tests(report):
    x=HALF-K
    assert 0<K<Q(1,4) and K*x<2*B
    assert 2*B/x**2<1 and 8*B*K/x**2<HALF
    assert x*(phi(K)-cubic(K))==Q(576507623599321,6250000000000000000)>0
    assert 2+2*v-3*c==Q(109471,50000)>0
    fourth=[bern(3,0,K,lambda u:cross(K+(HALF-K)*i/9,u)) for i in range(10)]
    coeffs=[tuple(dot(r,V) for V in zip(*fourth)) for r in inverse(9)]
    # Confirm interpolation at a second tensor grid.
    for i,j in product(range(10),range(4)):
        s=Q(1+2*i,20)
        t=Q(1+2*j,8)
        assert dot(basis(9,s),[dot(vec,basis(3,t)) for vec in coeffs])==cross(K+(HALF-K)*s,K*t)
    stats=[
      certify([bern(6,0,K,short)],True),
      certify([bern(3,K,HALF,lambda k:(HALF+k)*(HALF-degree(k)))],True),
      certify([bern(6,K,HALF,lambda k:(HALF+k)**2*((1+v+3*c*k)*degree(k)
                             -c*degree(k)**2-derivative(k)))],True),
      rectangular(coeffs),
      certify([bern(12,K,HALF,lambda k:(HALF+k)**4*(-4*tangent(k)*degree(k)
                             -(tangent(k)-a-v*k-c*k*k)**2))],True)]
    assert [z[0] for z in stats]==[8,1,2,32,1]
    report['profile']=[{'cells':t,'depth':d,'least':str(m)} for t,d,m in stats]

def tariff_cells(price,R0):
    alpha,kappa,L,C0=price
    assert abs(L)<=HALF
    p=2*K
    def curve(s,x,y,t):
        heavy=(2*B*(1+t)/(1-t) if x==0 else
                    2*B*(1+t)**2/(1-p**2) if x==1 else 2*cubic(t*HALF))
        light=2*B*(1+t)-R0*t+t*(heavy/(1+t) if y==0 else heavy-Q(4,27)*t*t)
        actual=(HALF+s*L)*heavy+(HALF-s*L)*light+alpha*t*t-s*kappa*t-C0
        return actual*(1+t)*(1-t if x==0 else 1)
    results=[]
    for s in (-1,1):
        for lo,hi,codes in [(0,p,[0]),(p,1,[1,2])]:
            candidates=[bern(5,lo,hi,lambda t:curve(s,x,y,t)) for x in codes for y in (0,1)]
            results.append(certify(candidates))
    return sum(i for i,d,m in results),max(d for i,d,m in results),min(m for i,d,m in results)

def forms(tariffs,extra,report):
    scalar_tests(report)
    results=[tariff_cells(q,R) for q in sorted(tariffs)]
    assert len(results)==334
    assert sum(v[0] for v in results)==5693
    assert max(v[1] for v in results)==23
    assert min(v[2] for v in results)>=0
    example=tariff_cells(extra,Q(969,5000))
    report['prices']={'count':len(results),'cells':sum(v[0] for v in results),
      'depth':max(v[1] for v in results),'exact_zero':sum(not v[2] for v in results),
      'separation':{'cells':example[0],'depth':example[1],'minimum':str(example[2])}}


def main():
    if len(sys.argv)!=2:
        raise SystemExit("usage: python -I -S -B independent.py PATH_TO_ANC")
    doc,example,report=load(Path(sys.argv[1]))
    C=hosts()
    E,tariffs=sign_checks(C,doc,report)
    extra=separate(example,E[4][0],report)
    forms(tariffs,extra,report)
    print(json.dumps(report,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
