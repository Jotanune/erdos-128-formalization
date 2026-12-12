#!/usr/bin/env python3
"""Read only integer quantities. Shared by the independent checks."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, gzip, json, re, sys, itertools
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
src=Path(sys.argv[1])
db=src/'data'
def number(b):return int.from_bytes(b,'little')
def zig(x):return x//2 if not x%2 else -1-(x//2)
def unpack(w,z,n,signed=False):
    a=[(z>>(j*w))%(1<<w) for j in range(n)]
    assert z>>(n*w)==0
    return list(map(zig,a))if signed else a
class Reader:
    def __init__(self,path,version=None):
        self.b=path.read_bytes()
        self.i=0
        if version is not None:assert self.next()==version
    def read(self,t):
        i=self.i
        self.i+=t
        assert self.i<=len(self.b)
        return number(self.b[i:self.i])
    def next(self):return self.read(self.read(2))
    def sint(self):return zig(self.next())
    def vec(self,n,signed=True):return unpack(self.next(),self.read(self.next()),n,signed)
    def frac(self):return Q(self.sint(),self.next())
    def stop(self):assert self.i==len(self.b),(self.i,len(self.b))
def decmat(k,n,q,X,Z,V,s,rank,D,L):
    assert s>0 and min(D)>=0 and len(D)==rank
    assert len(L)==rank*2*n and len(q)==n
    A=[L[i*rank:i*rank+rank] for i in range(2*n)]
    C=[[a*b for a,b in zip(u,D,strict=True)]for u in A]
    for i in range(2*n):
        for j in range(2*n):
            h=(i%n)*n+j%n
            target=X[h]if i<n and j<n else V[h]if i>=n and j>=n else (
                -q[i%n]*q[j%n]+(Z[h]if i<n else -Z[h]))
            assert sum(a*b for a,b in zip(A[i],C[j],strict=True))==target*s,(k,i,j)
def fields():
    ms={}
    for path in (src/'Bound23/Factors').glob('Mat*.lean'):
        text=path.read_text(encoding="utf-8-sig")
        lines=[a for a in text.splitlines()if a.startswith(('def matrix','def square'))]
        assert len(lines)%2==0
        for m0,m1 in zip(lines[::2],lines[1::2],strict=True):
            k,n,qw,q,Xw,X,Zw,Z,Vw,V=map(lambda x:int(x,0),re.findall(r'0x[0-9a-fA-F]+|\d+',m0))
            k2,s,r,dw,d,lw,l=map(lambda x:int(x,0),re.findall(r'0x[0-9a-fA-F]+|\d+',m1))
            assert k==k2 and k not in ms
            Qv=unpack(qw,q,n,True)
            M=[unpack(w,u,n*n,True) for w,u in ((Xw,X),(Zw,Z),(Vw,V))]
            decmat(k,n,Qv,*M,s,r,unpack(dw,d,r),unpack(lw,l,r*2*n,True))
            ms[k]=Qv,M[0],M[2]
    allfields={}
    for path in (src/'Bound23/Patterns').glob('Shelf*.lean'):
        for line in path.read_text(encoding="utf-8-sig").splitlines():
            if not line.startswith('def field'):continue
            k,N,G,n,g,jw,j,pw,p,*more=map(lambda x:int(x,0),re.findall(r'0x[0-9a-fA-F]+|\d+',line))

            assert k not in allfields and (N,g) in [(4,48),(6,96)]
            idx=unpack(jw,j,64)
            plus=unpack(pw,p,n)
            assert max(idx)<n and max(plus)<=2*g
            if '.matrix' in line:
                assert more==[k] and N==4
                q,X,V=ms.pop(k)
                assert len(q)==n
            elif '.square' in line:
                assert N==4
                q,X,V=unpack(*more,n,True),None,None
            else:
                assert '.one' in line and N==6 and not more
                q,X,V=None,None,None
            allfields[k]=(N,G,n,g,idx,plus,q,X,V)
    assert not ms and set(allfields)==set(range(649))
    return allfields
def cols(G,N):
    assert all((G>>(8*i+j))%2==(G>>(8*j+i))%2 and (G>>(8*j+j))%2==0 for i in range(N)for j in range(N))
    n=0
    for j in range(1,N):
        n=(n<<j)|((G>>(8*j))%(1<<j))
    return n
def read_atlas():
    code=[int(x)for x in re.search(r'def keys : Array ℕ :=\s*#\[([^]]+)\]',
            (src/'Price/Runs.lean').read_text(encoding='utf-8-sig'))[1].split(',')]
    assert len(code)==45
    return code
def tile(k):
    b=Reader(db/f'trays/H{k:03}.bin')
    T=[]
    for _ in range(45):
        t=[]
        for _ in range(b.read(2)):
            v=b.read(6)
            t.append((v%64,(v>>6)%64,(v>>12)%64,(v>>18)%64,(v>>24)%2,(v>>25)%2,v>>26))
        T.append(t)
    b.stop()
    return T
def layout():
    b=Reader(db/'stats/order.bin')
    xs=[]
    for _ in range(1017):
        a=b.read(4)
        xs.append((a//360,a//45%8,a%45))
    b.stop()
    assert len(set(xs))==len(xs)
    return xs
def saved(k):
    b=Reader(db/f'stats/M{k:03}.bin')
    out=[tuple(b.read(10)-2**79 for _ in range(8))for _ in range(1017)]
    b.stop()
    return out
def meta():
    info=json.loads((Path(sys.argv[2])/'summands.json').read_bytes())
    return dict(zip('ABCDEF',info['programs'],strict=True))
def ledger(letter):
    file=Path(sys.argv[2])/(letter+'.jsonl.gz')
    assert hashlib.sha256(file.read_bytes()).hexdigest()==meta()[letter]['gzip_sha256']
    count=0
    with gzip.open(file)as f:
        for i,line in enumerate(f):
            if b'"kind":"price"'in line:
                x=json.loads(line)
                assert x['num']>0 and x['den']>0 and x['id']==count
                count+=1
                yield i,x
    assert count==meta()[letter]['prices']

