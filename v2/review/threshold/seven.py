"""Independent exact check of the weighted partition price on seven positions.

python -I -S -B seven.py FORMAL_SRC FIXED_MASS_DIR

FIXED_MASS_DIR should contain en/anc and es/anc with the square tables.
No other Python script, assertion output, or numerical solution is read.
"""
from pathlib import Path
from itertools import permutations, combinations
from functools import lru_cache
from fractions import Fraction as Q
from hashlib import sha256
import sys, json, re, struct

if not __debug__ or sys.flags.optimize:
    raise RuntimeError("Run with assertions enabled")
if len(sys.argv)!=3:
    raise SystemExit(__doc__)
S=Path(sys.argv[1])
P=Path(sys.argv[2])
V=tuple(range(7))
FAC=5040
prices=(6*5448623422,6*550535257,6027862,3*1452168419,3*16726823478)
files={}
def read(root,file):
    b=(root/file).read_bytes()
    files[file]=sha256(b).hexdigest()
    return b
def unpack():
    a=read(S,'HostData/Plain7.lean').decode()
    w=int(re.search(r'def book7 : Book := ⟨107,0x([a-f0-9]+)⟩',a)[1],16)
    assert w<1<<(72*107)
    for k in range(107):
        cell=(w>>(72*k))%(1<<72)
        assert not cell>>56
        g=tuple(tuple((cell>>(8*i+j))&1 for j in V) for i in V)
        assert all(g[i][j]==g[j][i] and (i!=j or not g[i][j]) for i in V for j in V)
        assert all(not(g[i][j] and g[j][u] and g[i][u]) for i,j,u in combinations(V,3))
        yield g
def blocks():
    b=read(P,'en/anc/partition-squares.json')
    assert b==read(P,'es/anc/partition-squares.json')
    allb={}
    for rec in json.loads(b):
        r,key,t,f=(rec[x] for x in ('r','key','tag','F'))
        k=(7-r)//2
        assert r in (1,3,5) and 0<=key<1<<(r*(r-1)//2)
        assert (r,key) not in allb and len(f)>0 and all(len(x)==len(f) for x in f)
        assert len(t)==1<<(k*r+k*(k-1)//2) and min(t)>=0 and max(t)<len(f)
        assert all(type(u) is int for row in f for u in row)
        allb[r,key]=t,f
    assert [sum(a==r for a,_ in allb) for r in (1,3,5)]==[1,3,14]
    return allb
def masks(g):
    r=[]
    for i in V:
        r.append(sum(g[i][j]<<j for j in V))
    return r
def key(g,R,Y=()):
    bits=0
    a=0
    for v in Y:
        for i in R:
            bits+=g[i][v]<<a
            a+=1
    seq=Y if Y else R
    for j in range(len(seq)):
        for i in range(j):
            bits+=g[seq[i]][seq[j]]<<a
            a+=1
    return bits
def square_cost(g,blocks,orders):
    total=0
    def dot(r,h,u,v):
        _,data=blocks[r,h]
        return sum(a*b for a,b in zip(data[u],data[v],strict=True))
    cache=lru_cache(None)(dot)
    for p in orders:
        for r in (1,3,5):
            k=(7-r)//2
            R=p[:r]
            h=key(g,R)
            z=blocks.get((r,h))
            if z is None:continue
            t,f=z
            x=t[key(g,R,p[r:r+k])]
            y=t[key(g,R,p[r+k:])]
            total+=cache(r,h,x,y)
    return total

def cost4(g,nodes,z):
    # Summation over the 24 orders. The coefficient of the constant term
    # is the number of ordered pairs in the residual support times 2!.
    b=sum(not z[i] for i in nodes)
    s=-2*b*(b-1)
    for x,y in combinations(nodes,2):
        if not g[x][y]:continue
        u,v=(i for i in nodes if i not in (x,y))
        if z[x] and z[y]:continue
        if not z[x] and not z[y]:
            # Both orders of the edge and both orders of the remaining pair.
            s+=8*sum((1-3*(z[u]==j))*(1-3*(z[v]==j)) for j in (1,2,3))
        else:
            j=z[x]+z[y]
            # One label is nonzero. The other free pair has two orientations.
            s+=12*((1-3*(z[u]==j))*(z[v]==0)+(1-3*(z[v]==j))*(z[u]==0))
    return s
def cut_cost(g):
    u=masks(g)
    # First cost. For the other five positions the neighbourhood is forced.
    a1=120*sum({5:1,6:-12}.get(t.bit_count(),0) for t in u)
    # Second cost. For four positions both neighbourhoods are forced.
    a2=0
    for a,b in permutations(V,2):
        for l in V:
            if l==a or l==b:continue
            rem=127-(1<<a)-(1<<b)-(1<<l)
            if rem&u[a]&u[b]==rem:a2+=5*24*(1-3*g[a][l])
    a3=a4=a5=0
    for a,b,c in permutations(V,3):
        others=[i for i in V if i not in (a,b,c)]
        active=(not g[a][c] and not g[b][c])
        if not g[a][b]:
            if active:a3+=cost4(g,others,g[a])
            continue
        z=[g[a][i]+2*g[b][i] for i in V]
        a4+=cost4(g,others,z)
        if active:
            # Priority A, then C, then B, with labels 1,3,2.
            w=[1 if g[a][i] else 3 if g[c][i] else 2*g[b][i] for i in V]
            a5+=cost4(g,others,w)
    return (a1,a2,a3,a4,a5)
def main():
    receipt=read(S,'Balance/Receipt.lean').decode()
    assert '30240000000*Gram.costs j + 3600000000000000*Cuts.costs j < 0' in receipt
    costs=read(S,'Balance/Cuts/Data.lean').decode().split('#[',1)[1].split(']',1)[0]
    costs=[int(s.strip()) for s in costs.split(',')]
    gs=read(S,'data/balance/gram/costs.bin')
    gram=[x//2 if not(x&1) else -1-(x//2) for x, in struct.iter_unpack('<Q',gs)]
    assert len(gram)==len(costs)==107
    orders=list(permutations(V))
    assert len(orders)==FAC
    b=blocks()
    a=36*10**14
    d=6*10**6*FAC
    assert (a,d)==(3600000000000000,30240000000)
    seen=set()
    rows=[]
    bad=0
    margins=[]
    for j,g in enumerate(unpack()):
        orbit={key(g,p) for p in orders}
        assert orbit.isdisjoint(seen) and FAC%len(orbit)==0
        seen.update(orbit)
        z=square_cost(g,b,orders)
        assert z==gram[j]
        coeffs=cut_cost(g)
        c=sum(x*y for x,y in zip(prices,coeffs,strict=True))
        assert c==costs[j],(j,c,costs[j],coeffs)
        assert d*z+a*c<0
        margin=-Q(z,a)-Q(c,d)
        assert margin>0
        margins.append(margin)
        rows.append(dict(j=j,orbit=len(orbit),gram=z,features=coeffs,cut=c,margin=str(margin)))
        if Q(z,a)+Q(c,2*d)>=0:bad+=1
    assert len(seen)==133501 and len(rows)==107
    small=min(margins)
    assert small==Q(174998209249931,175000000000000)
    assert bad>0
    print(json.dumps(dict(sha256=files,script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                     min_gap=str(small),min_indices=[j for j,t in enumerate(margins) if t==small],
                     labelled=len(seen),orders_per_host=FAC,bad_if_cut_halved=bad,rows=rows),
                     indent=2,sort_keys=True))
if __name__=="__main__":
    main()

