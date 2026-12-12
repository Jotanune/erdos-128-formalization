"""Independent check of conditional PSD tables and order-nine and ten moments.

Enumerate every possible relabelling of a small root book and every orbit
of its wings explicitly. Use actual rows of the host adjacency matrix.
No project generators, host invariants, mark positions or native code
from the certificate are used. Run next to verify_projection_laws.py.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import argparse
from ast import literal_eval
import hashlib
from itertools import permutations,combinations
import json
from math import comb
from operator import mul,itemgetter
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_projection_laws as iso
if not __debug__:raise RuntimeError('Assertions required')


def signed(p,n):
    contents=p.read_bytes()
    if not n:
        assert not contents
        return []
    width,rem=divmod(len(contents),n)
    assert not rem and width
    mid=1<<(8*width-1)
    return [int.from_bytes(contents[i:i+width],'little')-mid
            for i in range(0,len(contents),width)]


def blocks(src,name):
    text=(src/'Projection/Grids'/(name+'.lean')).read_text('utf8')
    base,spec=re.search(r'bindGrids (\d+) (\[.*\])',text).groups()
    spec=literal_eval(spec)
    ncols=sum(n*k for n,k in spec)
    nm=sum(n*(n+1)//2 for n,_ in spec)
    directory=src/'data/projection'/name
    cols=signed(directory/'cols.bin',ncols)
    table=signed(directory/'matrix.bin',nm)
    for count,p in ((ncols,'cols'),(nm,'matrix')):
        offset,width,c=re.search(r'signed (\d+) \(bundleData% "data/projection/'+name+'/'+p+r'.bin" (\d+) (\d+)',text).groups()
        assert int(c)==count and int(offset)==1<<(8*int(width)-1)
        assert count*int(width)==(directory/(p+'.bin')).stat().st_size
    i=j=0
    for n,k in spec:
        assert (n==k==0) or (0<n<=int(base) and k>0)
        vectors=[cols[i+k*q:i+k*q+k]for q in range(n)]
        for a,x in enumerate(vectors):
            for b in range(a+1):
                assert sum(map(mul,x,vectors[b]))==table[j],(name,a,b)
                j+=1
        i+=n*k
    assert (i,j)==(ncols,nm)
    return dict(blocks=len(spec),active=sum(n>0 for n,k in spec),
                products=sum(n*(n+1)*k//2 for n,k in spec),entries=nm,
                coefficients=ncols,rank_budget=sum(k for n,k in spec),
                cols_sha=iso.hashed(directory/'cols.bin'),
                table_sha=iso.hashed(directory/'matrix.bin'))


def matrices(src,name,groups):
    s=(src/'Projection/Grids'/(name+'.lean')).read_text('utf8')
    dims=literal_eval(re.search(r'bindGrids 512 (\[.*\])',s)[1])
    z=iter(signed(src/'data/projection'/name/'matrix.bin',sum(n*(n+1)//2 for n,k in dims)))
    for (n,k),labels in zip(dims,groups,strict=True):
        assert n in (0,len(labels))
        if not n:
            yield [[0]*len(labels)]*len(labels)
            continue
        a=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1):
                a[i][j]=a[j][i]=next(z)
        yield a
    assert next(z,None) is None


def remap(p,x):
    return sum((x>>u&1)<<j for j,u in enumerate(p))


def factor_index(src,r,m):
    """Classify a rooted flag by explicit orbit enumeration once."""
    roots=iso.certificate(src,r)
    directory=src/'data/projection'
    groups=json.loads((directory/f'colour{r}.json').read_bytes())
    all_roots={}
    orbits=[]
    wing_actions=[]
    for q in permutations(range(m)):
        bit=[(i,j)for i,j in combinations(range(m),2)]
        order=[bit.index(tuple(sorted(ij)))for ij in combinations(q,2)]
        wing_actions.append((q,[remap(order,x)for x in range(1<<len(bit))]))
    for h,(g,labels) in enumerate(zip(roots,groups,strict=True)):
        iso.verify_shape(g)
        autos=[]
        for p in permutations(range(r)):
            key=iso.permuted(g,p)
            inv=tuple(p.index(k)for k in range(r))
            ident=all_roots.setdefault(key,(h,[remap(inv,a)for a in range(1<<r)]))
            assert ident[0]==h
            if key==g:autos.append([remap(p,a)for a in range(1<<r)])
        orbit={}
        for i,(edge,*x) in enumerate(labels):
            assert len(x)==m
            for aut in autos:
                y=tuple(aut[t]for t in x)
                for q,e in wing_actions:
                    lookup=(e[edge],*(y[v]for v in q))
                    assert orbit.setdefault(lookup,i)==i
        orbits.append(orbit)
    return groups,{k:(h,perm,orbits[h])for k,(h,perm)in all_roots.items()}


def setups(n,r,m):
    # Enumerate unordered splits once. The outside set has size 2m.
    for q in combinations(range(n),r):
        u=tuple(i for i in range(n)if i not in q)
        h=tuple(remap(q,a)for a in range(1<<n))
        yield itemgetter(*q),itemgetter(*u),h,u


def pairs(orbit,a,b,c,d,p,q,r,s,u,v,w,z):
    return ((orbit[(p>>v&1,a,b)],orbit[(r>>z&1,c,d)]),
            (orbit[(p>>w&1,a,c)],orbit[(q>>z&1,b,d)]),
            (orbit[(p>>z&1,a,d)],orbit[(q>>w&1,b,c)]))


def sums(src,r):
    m=3 if r==4 else 2
    n=r+2*m
    directory=src/'data/projection'
    groups,lookup=factor_index(src,r,m)
    names=['five_%d'%i for i in range(5)] if n==9 else ['ten%d_%d'%(r,i)for i in range(2)]
    grids=list(zip(*(matrices(src,p,groups) for p in names),strict=True))
    pattern=list(setups(n,r,m))
    sample=range(2*m)
    triples=[(a,tuple(i for i in sample if i not in a))
             for a in combinations(sample,m)if a[0]==0]
    assert len(triples)*2==comb(2*m,m)
    for g in iso.certificate(src,n):
        totals=[0]*len(names)
        for pull,other,h,u in pattern:
            key=tuple(map(h.__getitem__,pull(g)))
            family,convert,orbit=lookup[key]
            tail=other(g)
            x=[convert[h[row]]for row in tail]
            if m==2:
                p=pairs(orbit,*x,*tail,*u)
                for j,mat in enumerate(grids[family]):
                    totals[j]+=sum(mat[a][b]for a,b in p)
            else:
                def triple(a,b,c):
                    e=(tail[a]>>u[b]&1)+2*(tail[a]>>u[c]&1)+4*(tail[b]>>u[c]&1)
                    return orbit[e,x[a],x[b],x[c]]
                A,B=grids[family]
                a=b=0
                for l,q in triples:
                    i=triple(*l)
                    j=triple(*q)
                    a+=A[i][j]
                    b+=B[i][j]
                totals[0]+=a
                totals[1]+=b
        yield totals


def hosts(src,r):
    directory=src/'data/projection'
    n=9 if r==5 else 10
    k=5 if r==5 else 2
    data=[hashlib.sha256()for _ in range(k)]
    minimum=[None]*k
    if n==9:
        expected=[signed(directory/f'five_{j}/height.bin',410)for j in range(k)]
        D=[iso.parts(x,9,10)for x in iso.read(directory/'deckD.bin',12)]
    else:
        expected=[signed(directory/f'measured{r}/{j}.bin',12172)for j in 'ab']
    for i,totals in enumerate(sums(src,r)):
        for j,t in enumerate(totals):
            data[j].update(('%d\n'%t).encode())
            if n==9:
                gap=42*sum(expected[j][a%512]for a in D[i])-t
                assert gap>=0,(r,i,j,gap)
                if minimum[j]is None or gap<minimum[j]:
                    minimum[j]=gap
            else:
                assert t==expected[j][i],(r,i,j,t,expected[j][i])
    nrow=i+1
    assert nrow==(1897 if r==5 else 12172)
    splits=comb(n,r)*comb(n-r,(n-r)//2)//2
    return dict(order=n,roots=r,hosts=nrow,unordered_splits_per_host=splits,
                views=nrow*splits,amounts=k*nrow,
                sha256_decimal_lines=[x.hexdigest()for x in data],
                **(dict(minimum_slack=minimum)if r==5 else {}))


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,required=True)
    a.add_argument('--parts',nargs='+',choices=['4','5','6','PSD'],default=['4','5','6','PSD'])
    opt=a.parse_args()
    src=opt.formal/'src'
    report={}
    for part in opt.parts:
        if part=='PSD':
            tests={p.name:blocks(src,p.name)for p in sorted((src/'data/projection').iterdir())
                   if (p/'cols.bin').is_file()}
            report[part]={'tables':tests}
            for k in ('blocks','active','products','entries','coefficients','rank_budget'):
                report[part][k]=sum(rec[k]for rec in tests.values())
        else:
            report[part]=hosts(src,int(part))
    print(json.dumps(report,indent=2,sort_keys=True))

