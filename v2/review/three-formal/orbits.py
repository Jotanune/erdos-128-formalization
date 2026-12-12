#!/usr/bin/env python3
"""Verify the assignment of proper colourings to six-position tests.
Usage: python -I -S -B orbits.py path/to/formal/src
Reads the output of second_pass.py beside this file.
"""
from pathlib import Path
from itertools import permutations, product, combinations
import re, json, sys, hashlib
if not __debug__: raise RuntimeError("Enable assertion checking")
src=Path(sys.argv[1])
sheet=(src/'Colours'/'Orders.lean').read_text(encoding="utf-8-sig")
book=int(re.search(r'book6 : Book := ⟨38,(0x[0-9a-f]+)⟩',
  (src/'HostData'/'Plain6.lean').read_text(encoding='utf-8-sig'))[1],16)
raw=(src/'data/colours/assign.bin').read_bytes()
assert len(raw)==38*729*16
def values(name):
    t=re.search(r'def '+name+r'\s+:[^\[]*\[([^\]]*)\]',sheet)[1]
    return [int(x,0)for x in t.split(',')]
reps=values('representatives')
assert len(reps)==len(set(reps))==307
def decperm(z,n):
    p=tuple((z>>(11+3*i))&7 for i in range(n))
    assert set(p)==set(range(n))
    assert all((z>>(35+3*p[i]))&7==i for i in range(n))
    return p
ps=[decperm(x>>(60*i),6)for x in values('sextuples')for i in range(60)]
ts=[decperm(x,3)for x in values('colours')]
assert len(ps)==len(set(ps))==720 and len(ts)==len(set(ts))==6
def edges(j):
    return tuple(tuple((book>>(72*j+8*i+k))&1 for k in range(6))for i in range(6))
def colour(c):return tuple((c//3**i)%3 for i in range(6))
def valid(c,d):return all(c[i]!=c[j]or not d[i][j]for i,j in product(range(6),repeat=2))
def unpack(n):return colour(n%729),edges(n//729)
def reorder(c,d,s,t):
    return tuple(t[c[i]]for i in s),tuple(tuple(d[i][j]for j in s)for i in s)
def encode(c,d):
    k=0
    for v in c:k=k*3+v
    for a,b in combinations(range(6),2):k=k*2+d[a][b]
    return k
def key(c,d):
    return min(encode(*reorder(c,d,s,t))for s in ps for t in ts)
def decode(z):
    s=z>>15
    a=tuple((s//3**i)%3 for i in reversed(range(6)))
    d=[[0]*6 for i in range(6)]
    for i,(u,v)in enumerate(combinations(range(6),2)):
        d[u][v]=d[v][u]=(z>>(14-i))&1
    assert encode(a,d)==z
    return a,d
ct=0
for j in range(38):
    d=edges(j)
    assert all(d[i][k]==d[k][i] and not d[i][i] for i,k in product(range(6),repeat=2))
    assert all(d[x][y]+d[y][z]+d[z][x]<3 for x,y,z in combinations(range(6),3))
    for k in range(729):
        c=colour(k)
        i=16*(729*j+k)
        b=int.from_bytes(raw[i:i+16],'little')
        if not valid(c,d):
            assert b==0
            continue
        ct+=1
        p,t=decperm(b,6),decperm(b>>64,3)
        assert reorder(c,d,p,t)==unpack(reps[b%2048])
anchors={}
for i,x in enumerate(reps):
    c,d=unpack(x)
    assert valid(c,d)
    q=key(c,d)
    assert q not in anchors
    anchors[q]=i
results=json.loads(Path(__file__).with_name('readout.json').read_bytes())['results']
links=sorted((anchors[key(*decode(z))],z,k)for z,k,*_ in results)
assert [n for n,_,_ in links]==list(range(len(reps)))
print(json.dumps(dict(assign_sha256=hashlib.sha256(raw).hexdigest(),
     hosts=38,colourings=729,proper_views=ct,perms=len(ps),names=len(ts),
     matched=len(links),fields=['lean_ordinal','published_representative','grouped_integer'],
     assignments=links),indent=1))
