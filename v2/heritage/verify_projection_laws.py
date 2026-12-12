"""Check host extensions, all deletion maps and assignment multiplicities.

No project reader, graph package or optimizer is imported. A deletion type
is checked by finding an actual isomorphism, independently of the hash
used to read the formal lookup table. Python 3.11+.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
import hashlib
from itertools import combinations as choose
import json
from math import comb,factorial
from pathlib import Path
import re
if not __debug__:raise RuntimeError('Assertions required')


def hashed(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()


def read(p,size):
    data=p.read_bytes()
    assert len(data)%size==0
    return (int.from_bytes(data[i:i+size],'little')for i in range(0,len(data),size))


def parts(x,n,width=4):
    return tuple((x>>(width*i))% (1<<width)for i in range(n))


def certificate(src,n):
    if n<=8:
        name='EightBase' if n==8 else 'Plain'+str(n)
        f=(src/'HostData'/(name+'.lean')).read_text('utf8')
        size,hexcode=re.search(r'def book\d+ : Book := ⟨(\d+),0x(\w+)⟩',f).groups()
        word=int(hexcode,16)
        assert word<1<<(72*int(size))
        return [parts(word>>(72*j),n,8) for j in range(int(size))]
    return [parts(g,n,10)for g in read(src/'data/projection'/('book%d.bin'%n),16)]


def permuted(g,p):
    return tuple(sum((g[i]>>v&1)<<j for j,v in enumerate(p))for i in p)


def verify_shape(g):
    assert all(0<=a<1<<len(g) and not a>>i&1 for i,a in enumerate(g))
    for i,j in choose(range(len(g)),2):
        hit=g[i]>>j&1
        assert hit==g[j]>>i&1
        if hit:assert not g[i]&g[j]


def shape_key(g):
    # A separating aid only. Equal keys are tested by direct isomorphisms.
    deg=[a.bit_count()for a in g]
    return tuple(sorted((deg[i],tuple(sorted(deg[j]for j in range(len(g))if a>>j&1)),
                         tuple(sorted((a&b).bit_count()for b in g)))for i,a in enumerate(g)))


@lru_cache(maxsize=16384)
def domains(g):
    d=[x.bit_count()for x in g]
    c=[sum(1<<(4*d[j])for j in range(len(g))if row>>j&1)for row in g]
    out=defaultdict(int)
    for i,(a,b)in enumerate(zip(d,c,strict=True)):
        out[a,b]|=1<<i
    return out


def iso(g,h):
    if g==h:return True
    n=len(g)
    d=[x.bit_count()for x in g]
    allowed=domains(h)
    dom=[]
    for i,adj in enumerate(g):
        c=sum(1<<(4*d[j])for j in range(n)if adj>>j&1)
        options=allowed.get((d[i],c),0)
        if not options:return False
        dom.append(options)
    order=sorted(range(n),key=lambda j:(dom[j].bit_count(),-d[j]))
    def rec(k,used):
        if k==n:return True
        i=order[k]
        ways=dom[i]&~used
        while ways:
            bit=ways&-ways
            ways-=bit
            row=h[bit.bit_length()-1]
            old=dom.copy()
            for a in range(k+1,n):
                j=order[a]
                dom[j]&=row if g[i]>>j&1 else ~row
                if not dom[j]&~(bit|used):break
            else:
                if rec(k+1,used|bit):return True
            dom[:]=old
        return False
    return rec(0,0)


def unique(hosts):
    touched=defaultdict(list)
    for g in hosts:
        verify_shape(g)
        row=touched[shape_key(g)]
        assert all(not iso(g,h) for h in row)
        row.append(g)
    return sum(len(x)*(len(x)-1)//2 for x in touched.values())


def extensions(directory,n,old,new):
    ok=bad=count=0
    seen=set()
    for path in sorted(directory.glob('hints%d_*.bin'%n)):
        first=int(path.stem.split('_')[1])
        assert first*(1<<(n-1))==count
        for hint in read(path,12):
            i,mask=divmod(count,1<<(n-1))
            count+=1
            g=old[i]
            k=hint&65535
            if k==16383:
                a,b=(hint>>16)&15,(hint>>20)&15
                assert a<n-1 and b<n-1 and a!=b
                assert mask>>a&mask>>b&g[a]>>b&1
                bad+=1
            else:
                assert k<len(new)
                p=parts(hint>>16,n)
                v=parts(hint>>56,n)
                assert all(x<n and v[x]==j for j,x in enumerate(p))
                aug=(2*mask,)+tuple(2*r+(mask>>j&1)for j,r in enumerate(g))
                assert permuted(aug,p)==new[k]
                ok+=1
                seen.add(k)
    assert count==len(old)*(1<<(n-1)) and seen==set(range(len(new)))
    return dict(valid=ok,forbidden=bad,all=count)


def frame(directory,r,s,t):
    n=r+s+t
    patterns=set()
    out=[]
    for row in read(directory/f'design{r}{s}{t}.bin',12):
        p=parts(row>>16,n)
        inv=parts(row>>56,n)
        assert all(v<n and inv[v]==i for i,v in enumerate(p))
        left,middle,right=p[:r],p[r:r+s],p[r+s:]
        assert all(tuple(sorted(x))==x for x in (left,middle,right))
        patterns.add((left,middle,right))
        out.append(p)
    assert len(patterns)==len(out)==comb(n,r)*comb(s+t,s)
    return out


def materialize(directory,books,kind,r,t):
    n=r+t+1
    patterns=frame(directory,r,1,t)
    width=(10*len(patterns)+7)//8
    cols=read(directory/f'deck{kind}.bin',width)
    for g,bits in zip(books[n],cols,strict=True):
        assert bits<1<<(10*len(patterns))
        seen={}
        for p,row in zip(patterns,parts(bits,len(patterns),10),strict=True):
            edge,k=divmod(row,512)
            tail=p[r:]
            if t:
                assert edge==g[tail[0]]>>tail[1]&1
            else:
                # The last bit is unused for a single deletion.
                edge=0
            key=tuple(sorted(tail))
            if key in seen:
                assert t and seen[key]==(k,edge)
            else:
                h=permuted(g,p[:r])
                assert 0<=k<len(books[r]) and iso(h,books[r][k])
                seen[key]=(k,edge)
        assert len(seen)==comb(n,t+1)
        yield tuple(seen[pair]for pair in sorted(seen))


def check(src):
    directory=src/'data/projection'
    books={n:certificate(src,n)for n in range(7,11)}
    assert list(map(len,books.values()))==[107,410,1897,12172]
    assert books[8]==[parts(x,8,10)for x in read(directory/'book8.bin',16)]
    distinct={n:unique(book)for n,book in books.items()}
    ext={n:extensions(directory,n,books[n-1],books[n])for n in (9,10)}
    designs={}
    for path in sorted(directory.glob('design???.bin')):
        r,s,t=map(int,path.stem[-3:])
        designs[path.stem[-3:]]=len(frame(directory,r,s,t))
    data={}
    for kind,r,t in [('R',7,0),('D',8,0),('F',7,1),('M',8,1)]:
        total=ones=0
        for deck in materialize(directory,books,kind,r,t):
            total+=len(deck)
            ones+=sum(b for i,b in deck)
        assert total==comb(r+t+1,t+1)*len(books[r+t+1])
        data[kind]=dict(unordered=total,ordered=total*(t+1),
                        edge_deletions=ones if t else None,sha256=hashed(directory/f'deck{kind}.bin'))
    return dict(books={n:len(book)for n,book in books.items()},
                equal_key_pairs_requiring_exact_isomorphism=distinct,
                extensions=ext,designs=designs,decks=data)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,required=True)
    opt=a.parse_args()
    print(json.dumps(check(opt.formal/'src'),sort_keys=True,indent=2))

