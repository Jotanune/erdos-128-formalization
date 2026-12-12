"""Independent replay of the three-colour data published with the Lean proof.

Python 3.11+ and its standard library. Run with --formal path/to/formal
and --witness path/to/density4859.json.gz. The latter is the untouched
second certificate from either edition's supplement. No article code
is imported. The terminal computation compares two different rules for
maximizing the threshold parameters.
"""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"

import argparse
from pathlib import Path
from itertools import permutations, combinations
from functools import lru_cache
from fractions import Fraction as Q
import hashlib
import json
import re
import struct
import gzip

if not __debug__:
    raise SystemExit("Assertions required")
opt=argparse.ArgumentParser(description=__doc__)
opt.add_argument("--formal", type=Path, required=True)
opt.add_argument("--witness", type=Path, required=True)
args=opt.parse_args()
root=args.formal/'src'
dat=root/'data/colours'
raw=args.witness.read_bytes()
digest=hashlib.sha256(raw).hexdigest()
assert digest=='69798ebd6f99016a9bea3df3ee62c8cd5341e4e6268847150650eb3b78ccd973'
witness=json.loads(gzip.decompress(raw))
unit=witness['unit']
assert (witness["claim"],witness["guard"],unit)==("4859/20000","2433/10000",10**24)
assert (witness["lower"],witness["upper"],witness["trade"],witness["lambda"])==(
    "32441/100000","8537/25000","2321/5000","1/2")

def words(buf,width,sign=False):
    assert len(buf)%width==0
    for i in range(0,len(buf),width):
        n=int.from_bytes(buf[i:i+width],'little')
        yield -(n//2+1) if sign and n%2 else n//2 if sign else n

tables={}
cells=0
for name,source in {**witness["rows"],**witness["select"]}.items():
    raw=(dat/(name+".bin")).read_bytes()
    width,n,cap=struct.unpack_from("<HHI",raw,0)
    keys=list(words(raw[8:8+n*4],4))
    assert n==len(source)==len(set(keys)) and max(keys)+1==cap
    vals=list(words(raw[8+n*4:],12))
    assert vals[:width]==[0]*width and len(vals)==width*(n+1)
    rows={}
    for i,key in enumerate(keys,1):
        a=vals[i*width:(i+1)*width]
        b=source[str(key)]
        if name=='toward':
            # Verify the compact version at all meaningfully distinct
            # arguments, without assuming how the shift was chosen.
            assert len(a)==12 and len(b)==28
            for t in (0,1):
                m,o,*g=a[6*t:6*t+6]
                old=b[14*(1-t):14*(2-t)]
                assert sum(old)==m and min(g)>=0 and max(g)<=m
                for j,val in enumerate(g):
                    delta=sum((old[2*k+1]-old[2*k])*((mask>>j)&1)
                              for k,mask in enumerate((1,2,4,8,3,5,6)))
                    assert val-o==delta
        else:
            assert a==b
        if name in witness['select']:
            assert max(a[1:])<=a[0]
        rows[key]=a
    tables[name]=rows
    cells+=len(rows)
    assert cap>0 and width>0

grams={}
entries=padded=factors=0
for i,b in enumerate(witness["squares"]):
    raw=(dat/f"block{i:02}.bin").read_bytes()
    n,key,l=struct.unpack_from("<HHH",raw,0)
    tags=raw[6:6+l]
    t=6+l
    M=list(words(raw[t:t+12*n*n],12,True))
    F=list(words(raw[t+12*n*n:],6,True))
    assert n==len(b['codes'])+1==len(b['factors'])+1
    assert len(M)==len(F)==n*n and key==b['prefix']
    assert tags.count(0)+n-1==len(tags) and l==max(b['codes'])+1
    cols={}
    for a in range(n):
        col=F[a*n:(a+1)*n]
        if a==0:
            assert col==[0]*n
        else:
            assert col==[0]+[r[a-1] for r in b['factors']]
            assert tags[b['codes'][a-1]]==a
        cols[a]=col
    N={}
    for u,x in cols.items():
        for v,y in cols.items():
            value=sum(a*c for a,c in zip(x,y,strict=True))
            assert M[u*n+v]==value
            if u and v:
                N[b['codes'][u-1],b['codes'][v-1]]=value
            else:
                assert value==0
    label=(b['mode'],b['q'],key,b['mask'])
    assert label not in grams
    grams[label]=N
    entries+=(n-1)**2
    factors+=n-1
    padded+=n**3
assert (len(grams),entries,factors,padded)==(66,22879,1051,795097)

# Read the literal uncoloured book, representatives and hint table.
booktxt=(root/'HostData/Plain6.lean').read_text('utf8')
book=int(re.search(r'def book6 : Book := ⟨38,(0x[0-9a-f]+)⟩',booktxt)[1],16)
orderstxt=(root/'Colours/Orders.lean').read_text('utf8')
reps=[int(i) for i in re.findall(r'\d+',orderstxt.split('Array ℕ := #[')[1].split(']')[0])]
assert len(reps)==len(set(reps))==307
sn=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',orderstxt)]
orders=[(w>>(60*k))%(1<<60) for w in sn for k in range(60)]
names=[int(x) for x in re.findall(r'\d+',orderstxt.split('def colours : List ℕ := [')[1].split(']')[0])]

def decode(code,n):
    p=tuple((code>>(11+3*i))&7 for i in range(n))
    assert all(p[i]<n and (code>>(35+3*p[i]))&7==i for i in range(n))
    return p

S6=list(map(lambda x:decode(x,6),orders))
S3=list(map(lambda x:decode(x,3),names))
assert sorted(S6)==list(permutations(range(6)))
assert sorted(S3)==list(permutations(range(3)))
bookrows=[tuple(tuple((book>>(72*j+8*i+k))&1 for k in range(6))
              for i in range(6)) for j in range(38)]
colours=[tuple((v//3**i)%3 for i in range(6)) for v in range(729)]
hints=list(words((dat/'assign.bin').read_bytes(),16))
assert len(hints)==38*729
proper=0
for ix,z in enumerate(hints):
    d=bookrows[ix//729]
    c=colours[ix%729]
    if any(d[i][j] and c[i]==c[j] for i,j in combinations(range(6),2)):
        assert z==0
        continue
    proper+=1
    p=decode(z,6)
    t=decode(z>>64,3)
    r=reps[z%2048]
    assert tuple(t[c[i]] for i in p)==colours[r%729]
    assert tuple(tuple(d[i][j] for j in p) for i in p)==bookrows[r//729]
assert proper==5499

# Independent formulas for the compact fees. A flag is reduced before
# the lookup, including zero incidence and unused (hence zero) columns.
def code(c,d,n):
    x=0
    for i in range(n):
        x=3*x+c[i]
    for i in range(n):
        for j in range(i+1,n):
            x=x*2+d[i][j]
    return x

@lru_cache(None)
def triple(a,b,c,ab,ac,bc):
    return min((((9*x+3*y+z)*2+p)*2+q)*2+r for x,y,z,p,q,r in (
        (a,b,c,ab,ac,bc),(a,c,b,ac,ab,bc),(b,a,c,ab,bc,ac),(b,c,a,bc,ab,ac),
        (c,a,b,ac,bc,ab),(c,b,a,bc,ac,ab)))

def singleton(c,d,i,q):
    a=c[i]
    for j in range(q):
        a=2*a+d[i][j]
    return a

@lru_cache(None)
def pair(a,b,x,y,bit,m):
    return 2*min(((3*a+b)*m+x)*m+y,((3*b+a)*m+y)*m+x)+bit

def at(name,q,p,x,y,m=None):
    M=grams.get((name,q,p,m))
    return M.get((x,y),0) if M else 0

def panel(p,s,x,y,d,i):
    a=9*x-3
    r=25*d-6
    return (p[2*i]*(r-a)+p[2*i+1]*(r+a) if p else 0)+(
        s[i]*(100000*x-32441)*(34148-100000*y) if s else 0)

def band(v,x,i):
    return v[2*i]*(100000*x-32441)+v[2*i+1]*(8537-25000*x) if v else 0

def trade(c,d,i,j,k):
    cut=c[j]==0 and c[k]==1
    fees=5000*(25*(1-2*(c[i]==0))*cut*d[j][k]-(c[k]==1))
    return fees, 116050*cut*(c[i]==1)*(d[j][k]-d[i][j])

@lru_cache(None)
def endpoints(c,d):
    k1,k2,k3,k4=(code(c,d,n) for n in range(1,5))
    # Contributions common to both sample sizes are returned once.
    total=tables["V"].get(k4)
    if total:
        a=total[0]
        j=total[1+d[0][4]+2*d[1][4]+4*d[2][4]+8*d[3][4]]
    else:
        a=j=0
    x=singleton(c,d,2,2)
    y=singleton(c,d,3,2)
    for m in range(4):
        fee=at('N',2,k2,x,y,m)
        a+=fee
        j+=fee*((m>>d[1][4])&1)
    if c[4]!=c[0]:
        j=0
    sl=tables["slope"].get(k4,[0])[0]*(2*(d[0][4]+(c[4]==c[0]))-1)
    s=tables["sideV"].get(k3)
    v=tables["windowV"].get(k3)
    b=tables["SZV"].get(k4)
    first,second=trade(c,d,2,3,4)
    turn=tables["toward"].get(k2)
    r=2*d[0][2]+d[1][2]
    base,bonus=trade(c,d,0,3,4)
    slot=tables["J"].get(2*(3*c[1]+c[2])+d[1][2])
    t=d[0][1]+2*d[0][2]
    x=pair(c[1],c[2],d[0][1],d[0][2],d[1][2],2)
    y=pair(c[3],c[4],d[0][3],d[0][4],d[3][4],2)
    f=singleton(c,d,3,3)
    g=singleton(c,d,4,3)
    out=[]
    for end,mode in enumerate(('S','T')):
        val=end*(a*(20-40*d[0][4])-40*j-4*sl)
        val+=at(mode,1,k1,x,y)+at(mode,3,k3,f,g)
        for i in (0,1,2):
            z=i+3*(1-end)
            val+=panel(s,v,c[3]==i,c[4]==i,d[3][4],z)+band(b,c[4]==i,z)
        if turn:
            h=6*end
            val+=first*turn[h]+second*(turn[h+2+r]-turn[h+1])
        if slot:
            val+=base*slot[0]+bonus*slot[1+t+4*(1-end)]
        out.append(val)
    return out[0],out[1],a,j,sl,k2,k3,k4

def fees(c,d):
    first,last,a,j,sl,k2,k3,k4=endpoints(c[:5],tuple(r[:5] for r in d[:5]))
    k5=code(c,d,5)
    x,y,b=c[4]==0,c[5]==0,d[4][5]
    six=tables["R"].get(k4,[0])[0]*(2433-10000*b)
    six+=tables["deg"].get(k5,[0])[0]*(2-5*d[0][5])
    six+=tables["size"].get(k4,[0])[0]*(450*x*b-9*(18*x-2)-60*(3*x-1)*(3*y-1))
    six+=panel(tables["sideG"].get(k4),tables["windowG"].get(k4),x,y,b,0)
    six+=band(tables["SZG"].get(k5),y,0)
    F,H=trade(c,d,3,4,5)
    six+=F//5000*tables["pairs"].get(k3,[0])[0]
    if (t:=tables["E"].get(k3)):
        six+=F*t[0]+H*t[1+d[0][3]+2*d[1][3]+4*d[2][3]]
    six+=sl*(5*d[0][5]+2)
    six+=a*(-2+(25*b-10)*(1-2*d[0][4]))+j*(100*d[0][5]*b-50*b+20)
    p=triple(c[0],c[1],c[2],d[0][1],d[0][2],d[1][2])
    q=triple(c[3],c[4],c[5],d[3][4],d[3][5],d[4][5])
    six+=at('G',0,0,p,q)
    p=pair(c[2],c[3],2*d[2][0]+d[2][1],2*d[3][0]+d[3][1],d[2][3],4)
    q=pair(c[4],c[5],2*d[4][0]+d[4][1],2*d[5][0]+d[5][1],d[4][5],4)
    six+=at('G',2,k2,p,q)
    six+=at('G',4,k4,singleton(c,d,4,4),singleton(c,d,5,4))
    return first+six,last+six

out=[]
distinct=0
for i,r in enumerate(reps):
    c=colours[r%729]
    d=bookrows[r//729]
    m=sum(map(sum,d))//2
    lows=[[0]*6 for _ in range(6)]
    highs=[[0]*6 for _ in range(6)]
    lookup={}
    for p in S6:
        b=tuple(tuple(d[a][k] for k in p) for a in p)
        for t in S3:
            u=tuple(t[c[k]] for k in p)
            ix=u,b
            if ix not in lookup:
                lookup[ix]=fees(u,b)
            lo,hi=lookup[ix]
            lows[p[0]][p[5]]+=lo
            highs[p[0]][p[5]]+=hi
    distinct+=len(lookup)
    separate=sum(sum(map(max,x,y)) for x,y in zip(lows,highs,strict=True))
    shared=sum(max(sum(x),sum(y)) for x,y in zip(lows,highs,strict=True))
    article=Q(m,15)-Q(separate,unit)
    lean=Q(m,15)-Q(shared,unit)
    sign=4320*20000*(Q(4859,20000)-lean)*unit
    assert sign.denominator==1 and sign<0 and lean>=article>Q(4859,20000)
    out.append(dict(i=i,book=r//729,colour=r%729,orbit=len(lookup),article=str(article),
                    proof=str(lean),signed_integer=int(sign)))
assert distinct==622995 and endpoints.cache_info().currsize==24273
article_min=min(Q(x['article']) for x in out)
lean_min=min(Q(x['proof']) for x in out)
assert article_min==Q(75923191985862962907,312500000000000000000)
print(json.dumps(dict(certificate_sha256=digest,ordinary_classes=38,
    proper_refinements=proper,orbits=len(reps),order_five=endpoints.cache_info().currsize,
    order_six=distinct,permutations=4320*len(reps),tables=len(tables),entries=cells,
    gram_blocks=len(grams),factors=factors,gram_entries=entries,products_padded=padded,
    min_article=str(article_min),min_lean=str(lean_min),
    shared_gives_stricter_comparison=sum(x['article']!=x['proof'] for x in out),
    data=out),ensure_ascii=False,indent=2))

