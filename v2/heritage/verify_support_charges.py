"""Independent reconstruction of all objective, support and signed link rows.

Python >=3.11, standard library. Read only the original certificate archive,
supplement and Lean input table. Obtain all six-position types by actual
isomorphisms. Evaluate the quadratic guard by disjoint pairs, with no density
surrogate and no use of the packed-lookup rule to establish its entries.
"""
import argparse
import gzip
import hashlib
import io
import json
import math
import os
import zipfile
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path

for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[var]='1'
if not __debug__: raise RuntimeError("Enable assertions")

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def walk(a,p):
    if p:
        assert p.startswith('/')
        for k in p.split('/')[1:]:
            a=a[int(k)] if isinstance(a,list) else a[k]
    return a

def decode(path):
    f=io.BytesIO(path.read_bytes())
    def read():
        n=int.from_bytes(f.read(2),'little')
        b=f.read(n)
        assert len(b)==n
        return int.from_bytes(b,'little')
    assert read()==23004
    labels=read()
    columns=[read() for _ in range(80)]
    assert not f.read(1)
    return labels,columns


def run(folder,table,archive):
    base='CODEX_NATIVE_RESEARCH/density/'
    def load(name):
        data=archive.read(name)
        return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)
    roots=load(base+'S42/types.json.gz')
    hosts=load(base+'S43/replay.json')['catalogue']
    assert len(roots)==38 and len(set(hosts))==410==len(hosts)
    six=tuple(combinations(range(6),2))
    eight=tuple(combinations(range(8),2))
    code,board=decode(table)
    labels={}
    for i,rec in enumerate(roots):
        assert rec['tid']==i
        E={e for e,b in zip(six,rec['edges'],strict=True) if b}
        assert not any(set(combinations(t,2))<=E for t in combinations(range(6),3))
        idx={e:k for k,e in enumerate(six)}
        masks=set()
        for perm in permutations(range(6)):
            h=sum(1<<idx[tuple(sorted((perm[a],perm[b])))] for a,b in E)
            assert labels.setdefault(h,i)==i
            masks.add(h)
        assert len(masks)*rec['aut']==720
        # The hash check is separate from the isomorphism computation.
        z=[4+sum(k in e for e in E)for k in range(6)]
        tag=2*sum(z[a]*z[b] for a,b in E)
        assert (code>>(10*tag))%1024==i+64*len(E)
    assert len(labels)==5789
    cuts=[]
    for j,H in enumerate(hosts):
        v={e:int(H>>k&1) for k,e in enumerate(eight)}
        a=[[0,0] for _ in range(40)]
        row=[]
        for i,k in eight:
            left=[x for x in range(8) if x!=i and x!=k]
            t=sum(v[e]<<r for r,e in enumerate(combinations(left,2)))
            fee=t.bit_count()
            edge=v[i,k]
            label=labels[t]
            for s,p in [(label,1),(38,1),(39,fee)]:
                a[s][0]+=p
                a[s][1]+=p*edge
            row.append((label,edge,fee))
        assert a[38]==[28,H.bit_count()]
        for n,(x,y) in enumerate(a):
            for bit,w in enumerate((x,y)):
                assert board[2*n+bit]>> (416*j) & ((1<<416)-1) == 2*w
        cuts.append(row)
    assert all(c<(1<<(416*410)) for c in board)
    meta=json.loads((folder/'terms/summands.json').read_bytes())
    index=json.loads(gzip.decompress((folder/'prices.json.gz').read_bytes()))
    report=[]
    for sheet,panel in zip(meta['programs'],index['programs'],strict=True):
        p=sheet['program']
        filename=folder/('terms/'+p+'.jsonl.gz')
        assert sheet['gzip_sha256']==sha(filename)
        ix=panel['index']
        assert ix['program']==p
        src=load(ix['source'])
        weights=[walk(src,item['pointer'])['weights']for item in ix['basis']]
        links=walk(src,ix['link_pointer'])
        if p=='C': links=[links]
        m=len(weights)-1
        assert m in (1,2) and len(links)==m and sheet['nodes']==m+1
        x,y=map(Q,sheet['support'])
        T=math.lcm(x.denominator,y.denominator)
        l,h=int(T*x),int(T*y)
        assert 0<l<h<T
        steps=[[0]*410 for _ in range(77)]
        # For a fixed first pair there are 15 remaining pairs in its complement.
        for j,row in enumerate(cuts):
            for k,e,f in row:
                steps[2*k][j]+=T*e-l
                steps[2*k+1][j]+=h-T*e
                steps[76][j]+=(T*e-l)*(15*h-T*f)
        found=set()
        counts=Counter()
        width=0
        with gzip.open(filename) as lines:
            for raw in lines:
                row=json.loads(raw)
                kind=row['kind']
                if kind not in ('objective','guard','link'):
                    continue
                i=row['id']
                pos=row.get('node')
                key=(kind,i,pos)
                assert key not in found
                found.add(key)
                counts[kind]+=1
                u=[0]*(410*(m+1))
                if kind=='objective':
                    assert i==0 and pos is None and row['nodes']==list(range(m+1))
                    u=[H.bit_count() for H in hosts]*(m+1)
                    fee=sheet['a']
                    scale=Q(fee,28)
                elif kind=='guard':
                    assert 0<=i<=76 and 0<=pos<=m and row['nodes']==[pos]
                    u[pos*410:(pos+1)*410]=steps[i]
                    fee=weights[pos][i]
                    assert fee>0
                    scale=Q(fee,10**14*max(map(abs,u)))
                else:
                    assert 0<=i<38 and 0<=pos<m and row['nodes']==[pos,pos+1]
                    for q in range(410):
                        u[pos*410+q]=(m-pos)*steps[2*i][q]
                        u[(pos+1)*410+q]=-(pos+1)*steps[2*i+1][q]
                    fee=links[pos][i]
                    scale=Q(fee,28*(h-l)*10**18)
                assert fee==row['fee'] and fee!=0
                g=math.gcd(*u)
                assert g>0 and [x//g for x in u]==row['v']
                assert (scale*g).as_integer_ratio()==(row['num'],row['den'])
                width+=len(u)
        assert [counts[t] for t in ('objective','guard','link')]==[
            int(bool(sheet['a'])),77*(m+1),38*m]
        report.append(dict(program=p,rows=len(found),cells=width,counts=counts,
                           fee_source=hashlib.sha256(archive.read(ix['source'])).hexdigest(),
                           terms=sha(filename)))
    assert sum(x['rows']for x in report)==3+1078+304
    return dict(order_six_labelled=len(labels),order_six_types=len(roots),hosts=len(hosts),
        board_sha256=sha(table),board_cells=410*80,
        cells=sum(r['cells']for r in report),programs=report)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--supplement',required=True,type=Path)
    a.add_argument('--archive',required=True,type=Path)
    a.add_argument('--formal',required=True,type=Path)
    opt=a.parse_args()
    with zipfile.ZipFile(opt.archive) as z:
        print(json.dumps(run(opt.supplement,opt.formal/'src/data/accord/board.bin',z),
                         sort_keys=True, indent=2))

