"""Independent check of the four-site reserve offers.

Read the raw coefficients directly, expand the polynomials of both
orientations in a radix-eight monomial ring, and evaluate both endpoint
tables by subset and pairing counts. Require exact agreement with every
formal coefficient and the final primitive. Run alongside the other
verify_projection readers. Python standard library only.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import argparse
from ast import literal_eval
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations,combinations,combinations_with_replacement
from math import comb
from operator import mul
from pathlib import Path
import json
import re
import sys
import zipfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_projection_laws as iso
import verify_projection_prices as prices
from verify_projection_grams import signed,remap
if not __debug__:raise RuntimeError('Assertions required')


class Ring(dict):
    @classmethod
    def X(cls,j):return cls({1<<(3*j):1})
    @classmethod
    def value(cls,q):return q if isinstance(q,cls)else cls({0:q})if q else cls()
    def __add__(a,b):
        r=Ring(a)
        for k,v in Ring.value(b).items():
            r[k]=r.get(k,0)+v
            if r[k]==0:r.pop(k)
        return r
    __radd__=__add__
    def __neg__(a):
        return Ring({k:-v for k,v in a.items()})
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,Ring):
            return Ring({i:v*b for i,v in a.items()if v and b})
        out=defaultdict(int)
        for i,v in a.items():
            for j,w in b.items():out[i+j]+=v*w
        return Ring({k:v for k,v in out.items()if v})
    __rmul__=__mul__
    def __truediv__(a,q):return a*Q(1,q)
    def __pow__(a,n):
        assert n==2
        return a*a


def read_word(code):
    value=0
    last=-1
    while code:
        j=(code%32)-1
        assert last<=j and 0<=j<=26
        value+=1<<(3*j)
        code>>=5
        last=j
    return value


def bivariate(a,b,c):
    return [(0,0,a),(0,1,b),(1,1,c)]


types=[(0,0,0,0),(8,4,2,1),(12,12,3,3),(0,0,8,4),(8,4,10,5),(0,8,8,6),(8,8,8,7)]
def catalog(k):
    g=types[k]
    codes=[v for v in range(16)if all(not(t&v)for i,t in enumerate(g)if v>>i&1)]
    wings=[(a,b,e)for a,b in combinations_with_replacement(codes,2)for e in range(2 if not a&b else 1)]
    return codes,wings


def stencil(prefix,raw):
    west=prefix.startswith('s')
    sc=prefix.lower().startswith('sc')
    folder='S210R'if west else 'S203R'
    key='scBlaw'if sc else 'sdAlaw'
    h='0'if west else '1'
    source=raw('CODEX_NATIVE_RESEARCH/density/'+folder+'/inputs/'+key+h+'.json.gz')
    return source[int(prefix[(len(key)if west else 3):])]


class Table:
    def __init__(self,src,key,record):
        self.src=src
        self.key=key
        self.data=d=src/'data/projection/deposit'
        self.record=q=record
        self.west=west=key.startswith('s')
        self.sc=sc=key.lower().startswith('sc')
        self.weak=key in ('scBlaw44','scBlaw45')
        self.lo,self.hi=(1840,2950)if west else (2950,3197)
        self.dtype=h=q['type']if sc else {1:3,2:5,4:1,5:4}[q['t']]
        self.codes,self.wings=catalog(h)
        n=len(self.codes)
        self.D=D=2*(10**8 if sc else 10**4)
        self.buy=a=[D//2+v for v in q['x']]
        self.q=u=[D//2+v for v in q['q']]if sc else [0]*n
        self.pair=tuple(q.get('marks',(0,0)))
        assert len(a)==len(u)==n and 0<=min(a+u)<=max(a+u)<=D and max(self.pair)<4
        self.formal=s=(src/'Projection/Reserves'/(key+'.lean')).read_text('utf8')
        base=next(t for t in s.splitlines()if 'stamp 'in t)
        slots=[literal_eval(z)for z in re.findall(r'#(\[[\d,]+\])',base)]
        assert slots==[[i+16*j+256*e for i,j,e in self.wings],self.codes,
            [self.codes.index(k)if k in self.codes else 0 for k in range(16)],a,u]
        assert 'stamp %d %d '%(h,sum(x<<(8*i)for i,x in enumerate(types[h])))in base
        assert ('],%s,%s,%s,%d,'%(str(west).lower(),str(sc).lower(),str(self.weak).lower(),n))in base
        assert base.endswith('],%d,%d⟩,'%self.pair)
        self.scale=int(re.search(r'coefficients .+\)\) (\d+),',s)[1])
        self.words=[read_word(w)for w in iso.read(d/(key+'w.bin'),3)]
        assert len(set(self.words))==len(self.words)
        self.values=signed(d/(key+'c.bin'),len(self.words)*2)
        self.stats=Counter()

    def branch(self,side):
        # The formal table states two complete polynomial identities.
        # Check each independently against the raw lists of affine forms.
        s=side
        u,w=str(s),str(1-s)
        b=Q(23,1000)
        alpha=Q(2,5)
        L,H=Q(self.lo,10000),Q(self.hi,10000)
        theta=Ring.X(20)
        costs=list(map(Ring.X,range(21,27 if self.sc else 23)))
        rows=self.record['sides'][s]
        Z=list(map(Ring.X,range(5 if self.sc else len(self.codes))))
        unit=Ring.value(1)
        if self.sc:Z[0]=unit
        one=unit if self.sc else sum(Z)
        left=costs[s]-2*b*one**2
        right=costs[1-s]-2*b*one**2
        state=Ring()
        def pay(functions,terms):
            nonlocal state
            col=0
            blocks=[]
            for field in functions:
                blocks.append([sum(p*r[col+i]for i,p in enumerate(field))for r in xs])
                col+=len(field)
            assert all(len(r)==col for r in xs)
            for i,j,weight in terms:
                tot=Ring()
                for a,c in zip(blocks[i],blocks[j],strict=True):
                    for z,t in a.items():
                        for y,v in c.items():tot[z+y]=tot.get(z+y,0)+t*v
                state=state+tot*weight
            self.stats['feasible_forms']+=1
            self.stats['linear_combinations']+=len(xs)
        def single(am,field=Z):pay([field],[(0,0,am)])
        def dual(x,y,z,a=Z,c=Z):pay([a,c],bivariate(x,y,z))
        def rate(p,k):
            c1=4*b/(1+k)
            d=(4*b-c1)*(one-delta)
            dual(p-c1*delta**2,-2*delta*d,(one+k*delta)*d)
        if self.sc:
            density=L+(H-L)*theta
            masses=[Z[1],1-Z[1]]
            delta=2*masses[s]-1
            mutual=density-costs[0]-costs[1]
            m=1-2*Z[3+s]
            B=m+delta
            v=costs[2+s]
            C=costs[4+s]
            signs={'sign':delta,'cross':mutual}
            for j in range(1,5):
                signs['plus'+str(j)]=delta*Z[j]
                signs['minus'+str(j)]=delta*(1-Z[j])
            for j in (0,1):
                M=masses[j]
                A=Z[3+j]
                D=2*(M-A)
                g,k,h=costs[j::2]
                signs['mantel'+str(j)]=M**2/2-g
                signs['nonneg'+str(j)]=g
                signs['price'+str(j)]=alpha*M-g-mutual/2
                tests=(alpha-A,k,g-k,D**2/8-k,A*D-g+k,h,
                       mutual-2*h,alpha*D-g-k-2*h,2*alpha*A-g+k-mutual+2*h)
                signs.update({'geo%d_%d'%(j,i):x for i,x in enumerate(tests)})
            heavy=left-4*b*delta
            light=right+(density-4*b)*delta
            tax=heavy-Q(21,250)*delta**2
            signs['strong'+u]=tax
            signs['fill'+w]=light-Q(57 if self.weak else 59,1000)*delta**2
            gamma=Q(3,16)if self.weak else Q(4,27)
        else:
            assert len(Z)==len(self.codes)
            delta=sum(q*Q((1-2*s)*a,10000)for q,a in zip(Z,self.record['x'],strict=True))
            density=(one*(L+H)+theta*(H-L))/2
            heavy=left-4*b*one*delta
            light=right+(density-4*b*one)*delta
            signs={'pure'+u:heavy-7*b/3*delta**2,'light'+w:light-13*b/6*delta**2}
        for item in rows:
            tag,xs=item[0],item[-1]
            if tag=='gram':
                W=[a*c for a,c in combinations_with_replacement(Z,2)]+[p*theta for p in Z]+costs
                single(1,W)
            elif tag in signs:
                single(signs.pop(tag))
            elif self.sc:
                if tag=='ratio'+u:rate(heavy,Q(1,7))
                elif tag=='ratio'+w:rate(light,Q(9,5)if self.weak else Q(11,10))
                elif tag in ('retain'+u+'0','retain'+u+'1'):
                    rem=(delta*B+7*v)if tag[-1]=='0'else Q(15,8)*delta*B+v
                    pay([Z,Z,[unit],Z],[(0,0,left),(0,1,-4*b*delta),(1,1,2*b*delta*m),
                        (2,2,delta*v*B),(2,0,-2*delta*v),(2,3,-2*delta*v),(3,3,rem)])
                elif tag in ('direct'+u,'light'+w):
                    direct=m*B*left-delta*(2*b*B+m*v)
                    lower=B**2*right+2*delta*B*C+delta**2*v
                    dual(direct if tag=='direct'+u else lower,-2*delta*m*v,
                         B**2*(delta*m+v),[unit],[unit])
                elif tag=='left'+w:
                    dual(light-Q(111 if self.weak else 117,2000)*delta**2,
                         -2*delta*tax,delta*tax*(1+delta),Z,[unit])
                elif tag in ('tariff'+u,'tariff'+w):
                    l,q=(left,costs[s]+v)if tag[-1]==u else (right+alpha*delta,alpha*B-2*C)
                    y=delta*(q+gamma*delta*m)
                    dual(l+gamma*delta**2,-2*y,B*y,Z,[unit])
                else:raise ValueError((self.key,tag))
            elif tag=='curv'+u+'_0':rate(heavy,Q(11,12))
            elif tag=='curv'+w+'_0':rate(light,Q(21,10))
            elif tag.startswith('guard_'):
                guard=item[1]
                assert min(guard)>=0
                single(delta*sum(j*q for j,q in zip(guard,Z,strict=True))/10**9)
            else:
                mark=int(tag[-1])
                assert tag=='free'+u+'_'+str(mark)and 0<=mark<4
                removed=sum(Z[i]*(1+Q((1-2*s)*a,10000))
                         for i,a in enumerate(self.record['x'])if self.codes[i]>>mark&1)
                dual(left,-4*b*delta*one,2*b*delta*(one-removed))
        assert not signs
        expected={z:v for z,v in zip(self.words,self.values[s::2],strict=True)if v}
        assert state*self.scale==expected,(self.key,s)
        self.stats['nonzero_monomials']+=len(expected)
        self.stats['orientations']+=1



    def endpoints(self,hist):
        stamp=(self.src/f'Projection/Paid/{self.key}.lean').read_text('utf8')
        den,data=re.search(r'flat (\d+) (\[.*\])',stamp).groups()
        den=int(den)
        entries=literal_eval(data)
        n=sum(k for i,k in entries)
        idx=list(iso.read(self.data/(self.key+'p.bin'),2))
        values=signed(self.data/(self.key+'m.bin'),2*n)
        assert len(idx)==n and den>0
        # Independently compare the polynomial of the two offers with
        # the upper envelope of the two original branch polynomials.
        theta=Ring.X(20)
        time=theta if self.sc else (1+theta)/2
        rho=Q(self.lo,10000)+Q(self.hi-self.lo,10000)*time
        def term(i):
            assert 0<=i<=447
            if i>=441:return Ring.X(i-420) if i<447 else rho
            a,b=divmod(i,21)
            letter=lambda l:Ring.X(l) if l<20 else Ring.value(1)
            return letter(a)*letter(b)
        envelope=Ring()
        for word,a,b in zip(self.words,self.values[::2],self.values[1::2],strict=True):
            if self.sc:
                envelope+=Ring({word:max(a,b)})
            else:
                envelope+=Ring({word:Q(a+b,2)})
                envelope+=Ring({word&~(7<<60):Q(abs(a-b),2)})
        split=[Ring(),Ring()]
        m=0
        for i,k in entries:
            for j in range(m,m+k):
                q=term(i)*term(idx[j])
                for e in (0,1):split[e]+=values[2*j+e]*q
            m+=k
        assert envelope*den==self.scale*((1-time)*split[0]+time*split[1])
        self.stats['endpoint_terms']+=n
        self.stats['envelope_terms']+=len(envelope)
        # One-vertex and edge-conditioned products from the actual
        # masses. Symmetrize each pair exactly once in each direction.
        def single(code,mask):
            k=self.codes.index(mask)
            a=self.buy[k]
            b=self.D-a
            A=a if mask>>self.pair[0]&1 else 0
            B=b if mask>>self.pair[1]&1 else 0
            if code<20:
                if self.sc:return (self.D,a,self.q[k],A,B)[code]
                return self.D if k==code else 0
            return {20:self.D,27:a,28:b,29:a-A,30:b-B,31:self.D}[code]
        @lru_cache(maxsize=None)
        def feature(code):
            x,y=divmod(code,21) if code<441 else [(27,27),(28,28),(29,29),(30,30),
                                                     (28,29),(27,30),(31,31)][code-441]
            return [single(x,a)*single(y,b)+single(y,a)*single(x,b)
                    if code<441 or e else 0 for a,b,e in self.wings]
        result=[]
        for side in (0,1):
            pairs=[]
            m=0
            for i,k in entries:
                group=[0]*len(self.wings)
                for j in range(m,m+k):
                    coeff=values[2*j+side]
                    if coeff:
                        for a,x in enumerate(feature(idx[j])):group[a]+=coeff*x
                m+=k
                pairs.append((feature(i),group))
            @lru_cache(maxsize=None)
            def gram(i,j):return sum(u[i]*v[j]+u[j]*v[i] for u,v in pairs)
            result.extend(sum(c*gram(i,j)for (i,j),c in count.items())for count in hist)
        original=signed(self.data/(self.key+'o.bin'),820)
        assert result==original,(self.key,result[:2],original[:2])
        self.stats['endpoint_host_entries']+=820
        return [(self.hi*x-self.lo*y,10000*(y-x))for x,y in zip(result[:410],result[410:],strict=True)]


def moments(book):
    # For every four-subset, enumerate all identifications of its
    # induced graph. Count the three unordered pairings of its complement.
    # Each such pairing represents eight orders of those four vertices.
    lookup=defaultdict(list)
    index=[]
    for h,g in enumerate(types):
        for p in permutations(range(4)):
            f=iso.permuted(g,p)
            lookup[f].append((h,tuple(p.index(k)for k in range(4))))
        index.append({cell:i for i,cell in enumerate(catalog(h)[1])})
    multiplicity=[24//len(lookup[t])for t in types]
    assert sum(multiplicity)==41
    hist={k:[]for k in range(7)}
    for g in book:
        counts=[Counter()for g0 in types]
        for root in combinations(range(8),4):
            tail=[i for i in range(8)if i not in root]
            for k,perm in lookup[iso.permuted(g,root)]:
                head=[root[j]for j in perm]
                x=[remap(head,g[i])for i in tail]
                def wing(i,j):
                    a,b=sorted((x[i],x[j]))
                    return index[k][a,b,g[tail[i]]>>tail[j]&1]
                for i,j,z in ((1,2,3),(2,1,3),(3,1,2)):
                    pos=tuple(sorted((wing(0,i),wing(j,z))))
                    counts[k][pos]+=8
        assert sum(w*sum(c.values())for c,w in zip(counts,multiplicity))==40320
        for k,c in enumerate(counts):hist[k].append(c)
    return hist


def run(src,supp,raw):
    costs=prices.all_prices(src,supp,raw)
    hist=moments(iso.certificate(src,8))
    context=(src/'Projection/RevenueReserve.lean').read_text('utf8')
    names=[s[3:]for s in re.search(r'def register .+ := \[(.*)\]',context)[1].split(',')]
    rules={int(i):(int(j),prices.coupon(tag)) for i,j,tag in
          re.findall(r'^\s*\| (\d+) => ⟨(\d+),(⟨⟨.+⟩)⟩$',context,re.M)}
    assert len(set(names))==len(names)==44 and len(rules)==60
    total=Counter()
    refs={}
    for i,k in enumerate(names):
        q=Table(src,k,stencil(k,raw))
        for j in (0,1):q.branch(j)
        f=q.endpoints(hist[q.dtype])
        used=Counter()
        for n,(j,test)in rules.items():
            if j!=i:continue
            t='B'if n>3000 else 'C'
            assert q.west==(t=='B')
            label,row=costs[t,n]
            assert label.split('@')[0]==k
            a,b=prices.bands[t]
            assert q.lo*100<=a<b<=q.hi*100
            used.update(prices.check_poly(t,test,row,[f]))
            q.stats['placements']+=1
        assert 1<=q.stats['placements']<=2
        q.stats.update(used)
        refs[k]=dict(q.stats)
        total.update(q.stats)
    assert total['placements']==60 and total['orientations']==88
    return dict(policies=len(names),totals=dict(total),details=refs)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,required=True)
    a.add_argument('--supplement',type=Path,required=True)
    a.add_argument('--archive',type=Path,required=True)
    opt=a.parse_args()
    with zipfile.ZipFile(opt.archive)as z:
        def raw(k):return prices.unpack(z.read(k))
        report=run(opt.formal/'src',opt.supplement,raw)
        print(json.dumps(report,indent=2,sort_keys=True))

