"""Independent arithmetic and catalogue review.

python -I -S -B independent.py <formal>
Requires the signed Gram payloads, the seven-position book and the
integer cost table of the energy tests. No solver or external archive.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from math import comb, factorial
from collections import Counter
import json, sys, re, struct, hashlib

if not __debug__: raise RuntimeError('Assertions required')
src=Path(sys.argv[1])/'src'
ans={}
seen={}
def raw(file):
    b=(src/file).read_bytes()
    seen[file]=hashlib.sha256(b).hexdigest()
    return b
def scalar():
    # An identity of degree at most two in r and at most six in d.
    # Eight distinct d's suffice, including both endpoints of the interval.
    b=[Q(551,100),Q(4297,100),Q(12473,300),Q(769,20),Q(119,4)]
    for r,d in product((Q(0),Q(1,3),Q(1,2)),(Q(1,10)+Q(2*i,35)for i in range(8))):
        g=1+Q(15,2)*(d-r)
        S=(4*r-1)*(1-2*d)+(8*r-1)*d*d
        W=1-2*d+2*d*d
        t=(10*d-1)/4
        disc=sum(comb(4,i)*x*t**i*(1-t)**(4-i)for i,x in enumerate(b))
        assert disc==-49+742*d-2249*d**2+2960*d**3-1600*d**4
        assert 480*W*(8*d**3-g*S)==(30*W*(4*r-1)+15*d*d-(60*d-7)*W)**2+(3*d-1)**2*disc
        u=(Q(1,2)-d)/(1-d)
        for T in (Q(0),Q(1)):
            assert 16*(1-d)**2*(u*T+(u**2+(1-u)**2)*(r/2-T)-Q(1,16))==S-8*d*T
    ans['scalar_tests']={'quartic':24,'cut':48,'disc':8,'bernstein_min':str(min(b))}

def integer(z):return -(z//2)-1 if z%2 else z//2
def signed(b):return [integer(q)for q, in struct.iter_unpack('<Q',b)]
def array(a,n):return [a[j:j+n]for j in range(0,len(a),n)]
def read_gram():
    allb=json.loads(raw('data/balance/gram.json'))
    assert len(allb['blocks'])==18 and allb['scale']==36*10**14
    d={}
    check=0
    for b in allb['blocks']:
        h=raw('data/balance/gram/block%02d.bin'%b['id'])
        n,root,m=struct.unpack_from('<HHH',h)
        assert n==b['n']>0 and len(h)==6+m+16*n*n
        flag=h[6:6+m]
        assert max(flag)<n
        a=signed(h[6+m:])
        M=array(a[:n*n],n)
        F=array(a[n*n:],n)
        # Reordering the coordinates cannot change the multiset of columns.
        assert sorted(tuple(v)for v in F)==sorted(zip(*b['factors'],strict=True))
        for i,j in product(range(n),repeat=2):
            assert M[i][j]==sum(x*y for x,y in zip(F[i],F[j],strict=True))
            assert b['matrix'][i][j]==sum(u[i]*u[j] for u in b['factors'])
            check+=1
        key=b['roots'],root
        assert key not in d
        d[key]=flag,M
    observed=signed(raw('data/balance/gram/costs.bin'))
    assert len(observed)==107 and observed==allb['costs']
    ans['entries_checked']=check
    ans['sizes']=[len(M) for _,M in d.values()]
    return d,observed

def inner(G,r):
    a=0
    for j in range(len(r)-1,0,-1):
        for i in range(j-1,-1,-1):a=2*a+G[r[i]][r[j]]
    return a

def label(G,x,y):
    a=inner(G,y)
    for j in reversed(y):
        for i in reversed(x):a=2*a+G[i][j]
    return a

def labelled():
    # Adjoin a vertex whose neighbours form an independent set.
    gs=[(0,())]
    for n in range(7):
        h=[]
        for code,rows in gs:
            for m in range(1<<n):
                if any(m>>i&1 and row&m for i,row in enumerate(rows)):continue
                h.append((code+(m<<(n*(n-1)//2)),tuple(row+(((m>>i)&1)<<n)for i,row in enumerate(rows))+(m,)))
        gs=h
    return {i for i,_ in gs}

def hosts():
    h=raw('HostData/Plain7.lean').decode('utf-8-sig')
    a=int(re.search(r'def book7 : Book := ⟨107,0x([0-9a-fA-F]+)',h)[1],16)
    L=labelled()
    ans['labelled_hosts']=len(L)
    samples=[]
    for i in range(107):
        G=[[(a>>(72*i+8*x+y))&1 for y in range(7)]for x in range(7)]
        assert all(not G[x][x]for x in range(7))
        assert all(G[x][y]==G[y][x]for x,y in combinations(range(7),2))
        orbit={inner(G,p)for p in permutations(range(7))}
        assert orbit<=L
        L.difference_update(orbit)
        samples.append(G)
    assert not L
    return samples

def regroup(G,d):
    total,half=0,0
    for r in (1,3,5):
        k=(7-r)//2
        for x in permutations(range(7),r):
            key=r,inner(G,x)
            if key not in d:continue
            tag,M=d[key]
            y=[i for i in range(7)if i not in x]
            def coord(wing):
                orbit={tag[label(G,x,p)]for p in permutations(wing)}
                assert len(orbit)==1
                return next(iter(orbit))
            for z in combinations(y[1:],k-1):
                u=(y[0],)+z
                v=tuple(i for i in y[1:]if i not in z)
                i,j=coord(u),coord(v)
                term=M[i][j]*factorial(k)**2
                total+=2*term
                half+=(1+(i==j))*term
    return total,half

def balance():
    d,obs=read_gram()
    limits=raw('Balance/Cuts/Data.lean').decode('utf8').split('#[',1)[1].split(']',1)[0]
    costs=[int(i)for i in limits.split(',')]
    margins=[]
    alt=[]
    for i,(G,x,y) in enumerate(zip(hosts(),obs,costs,strict=True)):
        gt,wrong=regroup(G,d)
        assert gt==x,(i,gt,x)
        v=Q(y,30240*10**6)
        gap=-Q(x,36*10**14)-v
        assert gap>0,(i,gap)
        margins.append(gap)
        alt.append(-Q(wrong,36*10**14)-v)
    ans.update(dict(hosts_checked=len(margins),min_gap=str(min(margins)),min_gap_index=margins.index(min(margins)),
                    max_gap=str(max(margins)),off_diagonal_mutation_failures=sum(t<=0 for t in alt)))

def circuit():
    # All support patterns needed in the three-column circuit proof.
    checked=0
    for j in (2,3):
        for a,b in permutations(range(j),2):
            for y,z in product(range(1<<j),repeat=2):
                has=lambda u,i:bool((u>>i)&1)
                if not(has(y,b) and has(z,a))or min(y.bit_count(),z.bit_count())<2:continue
                assert has(y,a) or has(z,b) or any(c not in (a,b)and has(y,c)and has(z,c)for c in range(j))
                checked+=1
    ans['admissible_circuit_patterns']=checked

if __name__=='__main__':
    scalar()
    circuit()
    balance()
    ans['sha256']=seen
    print(json.dumps(ans,indent=2,sort_keys=True))

