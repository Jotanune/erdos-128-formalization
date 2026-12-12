"""Independent orbit and atom check for the nine- and ten-position charges.

A representative is used only after its rotation agrees with every
inspected adjacency bit of the labelled host. Check the two wings
separately, retaining decorations even when vertices coincide under
sampling. Recompute the root stabilizers by degree fibres and verify
the charge attached to every occurrence in every host. Python 3.11+.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import argparse
from array import array
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product, combinations
import json
from math import comb,factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_projection_laws as iso
from verify_projection_grams import signed,remap
if not __debug__:raise RuntimeError('Assertions required')


def decode(z,r):
    assert z<1<<59 and not z%2048
    a=iso.parts(z>>11,r,3)
    b=iso.parts(z>>35,r,3)
    assert all(x<r and b[x]==j for j,x in enumerate(a))
    return a


def autos(g):
    fibres=defaultdict(list)
    for i,x in enumerate(g):
        fibres[x.bit_count()].append(i)
    order=[i for v in fibres.values() for i in v]
    perm=[0]*len(g)
    for v in product(*(permutations(a)for a in fibres.values())):
        for i,j in zip(order,(k for p in v for k in p),strict=True):
            perm[i]=j
        if all(((x>>j)^(g[perm[i]]>>perm[j]))&1==0
               for i,x in enumerate(g)for j in range(i)):
            yield tuple(perm)


def unsigned(p,kind):
    a=array(kind)
    a.frombytes(p.read_bytes())
    if sys.byteorder!='little':a.byteswap()
    return a


def atom(q):
    assert q<1<<37
    return q%1024,q>>10&8191,q>>23&8191,q>>36


def decomposition(d,x):
    info=json.loads((d/f'atom{x}.json').read_bytes())
    assert info['slots']==16 and info['bits']==20
    f=iter(iso.read(d/f'atom{x}cells.bin',40))
    for j in range(info['hosts']):
        row=[]
        for _ in range(info['steps']):
            xx=next(f)
            for k in range(16):
                row.append(xx&1048575)
                xx>>=20
        assert not any(row[info['width']:])
        del row[info['width']:]
        assert max(row)<info['atoms']
        yield row
    assert next(f,None)is None


def wing_tags(r,m):
    m0=1<<(r*m)
    trans=[]
    pairs=list(combinations(range(m),2))
    for p in permutations(range(m)):
        new=[pairs.index(tuple(sorted(a)))for a in combinations(p,2)]
        trans.append((p,[remap(new,c)*m0 for c in range(1<<len(pairs))]))
    tags=[]
    for z in range(m0<<len(pairs)):
        edges,wing=divmod(z,m0)
        choices=[]
        for p,inner in trans:
            q=inner[edges]
            for j,i in enumerate(p):
                q+=((wing>>(r*i))%(1<<r))<<(r*j)
            choices.append(q)
        tags.append((max if m==2 else min)(choices))
    return tags


def actions(src,x,r,m,roots):
    d=src/'data/projection'
    tags=wing_tags(r,m)
    if m>1:assert tags==list(iso.read(d/f'dir{x}Tag.bin',2))
    index=unsigned(d/f'dir{x}Index.bin','H')
    offsets=unsigned(d/f'dir{x}Start.bin','I')
    table=unsigned(d/f'dir{x}Rows.bin','B'if m==1 else 'H')
    keys=unsigned(d/f'dir{x}Keys.bin','I')
    by=unsigned(d/f'party{r}start.bin','I')
    words=[decode(z,r)for z in iso.read(d/f'party{r}all.bin',8)]
    assert by[0]==0 and by[-1]==len(words)
    assert offsets[0]==0 and offsets[-1]==len(table)
    assert len(offsets)==len(keys)+1
    assert len(by)==len(roots)+1
    assert list(keys)==sorted(set(keys))
    for h,g in enumerate(roots):
        w=words[by[h]:by[h+1]]
        assert len(w)==len(set(w))
        assert set(w)==set(autos(g))
    for j,z in enumerate(keys):
        h,v=divmod(z,8192)
        assert v<len(tags) and index[h*len(tags)+v]==j
        assert offsets[j+1]-offsets[j]==by[h+1]-by[h]
        pieces=iso.parts(v,m,r)
        edges=(v>>(r*m))<<(r*m)
        for t in range(by[h],by[h+1]):
            p=words[t]
            val=edges
            for b,digit in enumerate(pieces):
                a=0
                for a0,i in enumerate(p): a|=(digit>>i&1)<<a0
                val|=a<<(r*b)
            assert tags[val]==table[offsets[j]+t-by[h]]
    return keys,index,len(tags),len(table),len(words)


def decorations(g,q,r,a):
    marks=0
    for j,v in enumerate(a):
        row=g[v]
        for k,pos in enumerate(q):marks|=(row>>pos&1)<<(r*j+k)
    for k,(i,j)in enumerate(combinations(a,2)):marks|=(g[i]>>j&1)<<(r*len(a)+k)
    return marks


def shape(z,r,m):
    v=iso.parts(z,3,64)
    return tuple(decode(k,u)for k,u in zip(v,(r,m,m)))


def samples(src,x,r):
    d=src/'data/projection'
    n=10 if r==8 else 9
    m=(n-r)//2
    roots=iso.certificate(src,r)
    hosts=iso.certificate(src,n)
    designs=iso.frame(d,r,m,m)
    steps=len(designs)
    assert steps==comb(n,r)*comb(2*m,m)
    atoms=[atom(z) for z in iso.read(d/f'atom{x}base.bin',5)]
    metadata=json.loads((d/f'atom{x}.json').read_bytes())
    assert (len(atoms),steps,len(hosts))==(metadata['atoms'],metadata['width'],metadata['hosts'])
    changes=[shape(z,r,m)for z in iso.read(d/f'atom{x}tag.bin',24)]
    assert len(changes)==len(set(changes))==factorial(r)*factorial(m)**2
    keys,index,width,shift_count,symmetries=actions(src,x,r,m,roots)
    for h,l,u,t in atoms:
        assert h<len(roots) and l<width and u<width
        assert keys[index[width*h+l]]==8192*h+l
        assert keys[index[width*h+u]]==8192*h+u
    moves=iter(iso.read(d/f'atom{x}witness.bin',2))
    at=set()
    for g,exposed in zip(hosts,decomposition(d,x),strict=True):
        known={}
        for q,j in zip(designs,exposed,strict=True):
            p,s,t=changes[next(moves)]
            h,l,u,k=atoms[j]
            at.add(j)
            head=tuple(q[i]for i in p)
            if head not in known:
                assert iso.permuted(g,head)==roots[h]
                known[head]=h
            else:
                assert known[head]==h
            a=tuple(q[r+i]for i in s)
            b=tuple(q[r+m+i]for i in t)
            assert decorations(g,head,r,a)==l and decorations(g,head,r,b)==u
            assert k==(g[a[0]]>>b[0]&1 if m==1 else 0)
    assert next(moves,None)is None and len(at)==len(atoms)
    return dict(order=n,roots=r,free_per_block=m,represented=len(atoms),
                assignments=len(hosts)*steps,keys=len(keys),
                automorphisms=symmetries,transports=shift_count)


def category(name):
    if name.startswith(('mix5','ticket')):return 'C'
    if name.startswith(('mix7','purchase7')):return 'D'
    if name.startswith(('purchase8','ten8')):return 'E'
    assert name[-1]in 'ABCD'
    return name[-1]


def post(d,x):
    panels=list(decomposition(d,x))
    n=json.loads((d/f'atom{x}.json').read_bytes())['atoms']
    count=0
    for q in sorted((d/'amount').iterdir()):
        if category(q.name)!=x:continue
        ledger=signed(q/'cells.bin',n)
        dest=q/'host.bin'
        if x=='E':
            tag='gram8'+q.name[-1]if q.name.startswith('ten8')else 'buy'+q.name[-2]
            dest=d/'priced8'/(tag+'.bin')
        target=signed(dest,len(panels))
        assert [sum(map(ledger.__getitem__,row))for row in panels]==target,q.name
        count+=1
    return dict(tables=count,cells=n*count,host_totals=len(panels)*count,
                occurrences=len(panels)*len(panels[0])*count)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,required=True)
    a.add_argument('--parts',nargs='+',choices=list('ABCDE'),default=list('ABCDE'))
    opt=a.parse_args()
    src=opt.formal/'src'
    d=src/'data/projection'
    output={}
    for x in opt.parts:
        output[x]=dict(geometry=samples(src,x,{'A':1,'B':3,'C':5,'D':7,'E':8}[x]),
                       charges=post(d,x))
    print(json.dumps(output,indent=2,sort_keys=True))

