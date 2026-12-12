#!/usr/bin/env python3
"""Second exact calculation for Sparse halves in three-colourable triangle-free graphs.

Usage: python -I -S -B verify_independent.py /path/to/anc
Requires CPython 3.10+ and normal assertion checking.
Enumerate legal edge subsets separately for every labelled colouring.
Use the printed residual representatives only to test exhaustive agreement.
"""
from pathlib import Path
from itertools import combinations as pairs, permutations, product
from fractions import Fraction as Q
import hashlib, gzip, json, sys

if not __debug__:
    raise RuntimeError("Enable assertion checking")
base = Path(sys.argv[1])
digest = lambda s: hashlib.sha256(s).hexdigest()
targ = {'607': ('607/2500', '607/2500','32573/100000','6807/20000','469/1000'),
        '4859': ('4859/20000','2433/10000','32441/100000','8537/25000','2321/5000')}
cap = 10**24
family_units = dict(size=1, pairs=1, deg=1, R=1, slope=1, sideG=2, SZG=2, windowG=1,
                    sideV=12, SZV=12, windowV=6, toward=28)
allowed = dict(G=(0,2,4), N=(2,), T=(1,3), S=(1,3))
avoid = [1,2,4,8,3,5,6]
units = dict(E=9, J=9, V=17)
nni = lambda x:type(x) is int and x >= 0
def unique(x):
    assert len(x)==len(dict(x))
    return dict(x)
def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))
def read(key):
    raw=(base/('density'+key+'.json.gz')).read_bytes()
    obj=json.loads(gzip.decompress(raw),object_pairs_hook=unique)
    p=tuple(map(Q,targ[key]))
    assert tuple(Q(obj[k])for k in ('claim','guard','lower','upper','trade'))==p
    r,R,l,u,g=p
    h=Q(1,2)
    assert Q(obj['lambda'])==h and obj['unit']==cap
    assert Q(6,25)<=r<=R and Q(1,5)<=l<=1/(25*R-3) and Q(1,3)<u<=Q(2,5)
    assert (1-u)/(h-u)+(1-u)/u>25*R and 0<g<=max((h-u)/u,1/(25*R-4))
    assert 10**5 % l.denominator == 10**5 % u.denominator == 0
    data={}
    for d,rule in [(obj['rows'],family_units),(obj['select'],units)]:
        assert d.keys()==rule.keys()
        for name, entries in d.items():
            data[name]={}
            for ix,a in entries.items():
                assert str(int(ix))==ix and nni(int(ix)) and len(a)==rule[name] and all(map(nni,a))
                if name in units:
                    assert max(a)==a[0]
                data[name][int(ix)]=a
    assert sum(map(len,data.values()))==1189
    blocks={}
    count=0
    for b in obj['squares']:
        m,q,prefix,mask=(b[s]for s in ('mode','q','prefix','mask'))
        assert nni(q) and q in allowed[m] and nni(prefix)
        assert (nni(mask) and mask<4) if m=='N' else mask is None
        codes=b['codes']
        assert all(map(nni,codes)) and len(set(codes))==len(codes)
        count+=len(b['factors'])
        M=[[0]*len(codes) for _ in codes]
        # Form a sum of outer products, before evaluating any samples.
        for v in b['factors']:
            assert len(v)==len(codes) and all(type(z)is int for z in v)
            for i,z in enumerate(v):
                for j,t in enumerate(v):
                    M[i][j]+=z*t
        blocks.setdefault((m,q,prefix),[]).append((mask,{(a,c):M[i][j]
            for i,a in enumerate(codes) for j,c in enumerate(codes)}))
    assert (len(obj['squares']),count)=={'607':(63,895),'4859':(66,1051)}[key]
    return (R,l,u,g,data,blocks,digest(raw))

# Use unordered edge bits in lexicographic order, most significant bit first.
ranges={n:tuple(range(n))for n in range(7)}
arcs={n:list(pairs(range(n),2))for n in range(7)}
def vcode(c):
    return sum(a*3**i for i,a in enumerate(c[::-1]))
def bitword(bits):
    out=0
    for b in bits:
        out=(out<<1)|b
    return out
def encode(c,d,order):
    k=len(order)
    return (vcode(tuple(c[i]for i in order))<<len(arcs[k])) + bitword(d[order[i]][order[j]] for i,j in arcs[k])
def decode(n,code):
    a=code>>len(arcs[n])
    assert 0<=a<3**n
    c=tuple(a//3**i %3 for i in reversed(range(n)))
    d=[[0]*n for _ in c]
    for k,(i,j) in enumerate(reversed(arcs[n])):
        d[i][j]=d[j][i]=(code>>k)&1
    return c,d
def legal(n):
    codes=set()
    k=len(arcs[n])
    triples=[sum(1<<(k-1-arcs[n].index(ab))for ab in pairs(T,2))for T in pairs(range(n),3)]
    for col in product(range(3),repeat=n):
        val=vcode(col)<<k
        avail=sum(1<<(k-i-1) for i,(a,b)in enumerate(arcs[n])if col[a]!=col[b])
        masks=[s for s in triples if s&avail==s]
        x=avail
        while True:
            if all(x&m!=m for m in masks):
                codes.add(val|x)
            if x==0:break
            x=(x-1)&avail
    return codes
naming=tuple(permutations(range(3)))
def relabel(c,d):
    for pi in permutations(range(len(c))):
        k=len(arcs[len(c)])
        e=bitword(d[pi[i]][pi[j]]for i,j in arcs[len(c)])
        digits=[c[i]for i in pi]
        for perm in naming:
            index=0
            for z in digits:index=3*index+perm[z]
            yield pi[0],(index<<k)+e

def rows(t,c,d):
    n=len(c)
    R,l,u,g,data,blocks,_=t
    def fixed(nm,p):
        return data[nm].get(ix[p],(0,))[0]
    def side(x,e):
        return (25*e-3-9*x,25*e-9+9*x)
    def size(z):
        return (l.denominator*z-l.numerator,u.numerator-u.denominator*z)
    def window(x,y):
        return (10**5*x-10**5//l.denominator*l.numerator)*(10**5//u.denominator*u.numerator-10**5*y)
    def exchange(a,b,e):
        p=int(c[b]==0 and c[e]==1)
        return (g.denominator*(25*(1-2*(c[a]==0))*p*d[b][e]-(c[e]==1)),
                g.numerator*50*(c[a]==1)*p*(d[b][e]-d[a][b]))
    ix=[encode(c,d,ranges[k])for k in range(n)]
    flag={}
    def pair(q,k):
        if (q,k) not in flag:
            P=[]
            for j in (0,1):
                codes=[]
                for order in permutations(range(q+j*k,q+(j+1)*k)):
                    x=vcode(tuple(c[i]for i in order))
                    for i in order:
                        x=(x<<q)+bitword(d[i][:q])
                    for a,b in pairs(order,2):x=2*x+d[a][b]
                    codes.append(x)
                P.append(min(codes))
            flag[q,k]=tuple(P)
        return flag[q,k]
    def squares(m,q,k):
        return sum(M.get(pair(q,k),0)for mask,M in blocks.get((m,q,ix[q]),[]))
    # Keep one selector term for V and a separate term for each N square.
    Qs=[]
    v=data['V'].get(ix[4])
    if v:
        Qs.append((v[0],v[1+d[0][4]+2*d[1][4]+4*d[2][4]+8*d[3][4]]))
    for mask,M in blocks.get(('N',2,ix[2]),[]):
        a=M.get(pair(2,1),0)
        Qs.append((a,a*((mask>>d[1][4])&1)))
    A=fixed('slope',4)*(2*(d[0][4]+(c[0]==c[4]))-1)
    if n==6:
        x,y,e=(c[4]==0),(c[5]==0),d[4][5]
        T=fixed('size',4)*(450*x*e-9*(18*x-2)-60*(3*x-1)*(3*y-1))
        T+=fixed('pairs',3)*(25*(1-2*(c[3]==0))*x*(c[5]==1)*e-(c[5]==1))
        T+=fixed('R',4)*(R.numerator-R.denominator*e)
        T+=fixed('deg',5)*(2-5*d[0][5])
        T+=fixed('windowG',4)*window(x,y)
        T+=dot(data['sideG'].get(ix[4],(0,0)),side(x,e))
        T+=dot(data['SZG'].get(ix[5],(0,0)),size(y))
        T+=A*(5*d[0][5]+2)
        F,H=exchange(3,4,5)
        v=data['E'].get(ix[3])
        if v:
            T+=v[0]*F+v[1+d[0][3]+2*d[1][3]+4*d[2][3]]*H
        for w,a in Qs:
            T+=w*(-2+(25*e-10)*(1-2*d[0][4]))+a*(c[0]==c[4])*(100*d[0][5]*e-50*e+20)
        return T+squares('G',0,3)+squares('G',2,2)+squares('G',4,1)
    results=[]
    for theta in (0,1):
        block='T'if theta else 'S'
        value=squares(block,1,2)+squares(block,3,1)
        for w,a in Qs:
            value+=theta*(2*w*(10-20*d[0][4])-40*a*(c[0]==c[4]))
        value-=4*theta*A
        F,H=exchange(2,3,4)
        ps=data['toward'].get(ix[2])
        if ps:
            index=14*(1-theta)
            for mask in avoid:
                bit=(mask>>(2*d[0][2]+d[1][2]))&1
                value+=ps[index]*(F-bit*H)+ps[index+1]*(F+bit*H)
                index+=2
        F,H=exchange(0,3,4)
        v=data['J'].get(encode(c,d,(1,2)))
        if v:
            value+=F*v[0]+H*v[1+4*(1-theta)+d[1][0]+2*d[2][0]]
        for j in (0,1,2):
            x,y=c[3]==j,c[4]==j
            h=3*(1-theta)+j
            for tag,key,expr in [('sideV',3,side(x,d[3][4])),('SZV',4,size(y)),('windowV',3,(window(x,y),))]:
                vec=data[tag].get(ix[key])
                if vec:
                    value+=dot(vec[len(expr)*h:len(expr)*(h+1)],expr)
        results.append(value)
    return tuple(results)

def main():
    readouts=json.loads(Path(__file__).with_name('residuals.json').read_bytes(),object_pairs_hook=unique)
    src={z['case']:z for z in readouts}
    inputs={k:read(k)for k in targ}
    for k,t in inputs.items():assert t[-1]==src[k]['sha256']
    allcounts=[]
    B={k:{}for k in targ}
    report={}
    for n in range(1,7):
        words=legal(n)
        labelled=len(words)
        groups=0
        if n==6:
            reps={k:{i:Q(v) for i,v in src[k]['residuals']}for k in targ}
            assert len(reps['607'])==307 and reps['607'].keys()==reps['4859'].keys()
            queue=list(reps['607'])
        while words:
            leader=queue.pop() if n==6 else next(iter(words))
            c,d=decode(n,leader)
            assert encode(c,d,ranges[n])==leader
            mult=list(relabel(c,d))
            family={v for _,v in mult}
            assert family<=words
            words.difference_update(family)
            groups+=1
            if n==5:
                for k,t in inputs.items():
                    vals={v:rows(t,*decode(5,v))for v in family}
                    # Enumerate all 32 simultaneous endpoint substitutions.
                    b=max(sum(vals[v][theta[g]]for g,v in mult) for theta in product((0,1),repeat=5))
                    for v in family:B[k][v]=b
            if n==6:
                faces=[encode(c,d,list(js))for js in pairs(range(6),5)]
                m=(leader%2**15).bit_count()
                for k,t in inputs.items():
                    vals={v:rows(t,*decode(6,v))for v in family}
                    total=sum(vals[v]for _,v in mult)+sum(B[k][j]for j in faces)
                    value=Q(m,15)-Q(total,cap)
                    assert value==reps[k][leader] and value>Q(targ[k][0])
        assert (labelled,groups)==[(3,1),(15,3),(117,7),(1383,22),(24273,71),(622995,307)][n-1]
        allcounts.append([labelled,groups])
    assert not queue
    for k,t in inputs.items():
        low=min(reps[k].values())
        report[k]={'data_sha256':t[-1],'classes_verified':len(reps[k]),'minimum':str(low),'strict_margin':str(low-Q(targ[k][0]))}
    print(json.dumps({'labelled_and_orbits':allcounts,'checks':report},indent=2,sort_keys=True))
if __name__=='__main__':main()

