"""Generate and independently re-evaluate the seven-position Gram contribution.

Requires only the exact signed factors and totals in src/data/balance/gram.json.
Reconstructs the flag spaces by exhaustive enumeration of triangle-free
graphs with frozen roots. COORDINATES specifies the selected root patterns
and permutes the lexicographically sorted wing orbits to the coordinates
of those factors. The extra --historical option checks those permutations
against the author's text tables locally, without running external code.
Use python -I -S -B emit_balance_gram.py, or add --historical PATH.tar.gz.
"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[v]='1'
from itertools import combinations as choose, permutations
from pathlib import Path
import re,sys,json,hashlib
if not __debug__:raise SystemExit('Assertions required')
Z=Path(__file__).resolve().parent
S=Z/'src'
T=S/'Balance/Gram'
H=S/'data/balance/gram'
D=H.parent/'gram.json'
COORDINATES=(
    (5,0,(0, 5, 4, 15, 3, 14, 11, 25, 2, 13, 10, 24, 8, 22, 19, 30, 1, 12, 9, 23, 7, 21, 18, 29, 6, 20, 17, 28, 16, 27, 26, 31)),
    (5,512,(0, 23, 22, 5, 21, 4, 3, 8, 2, 14, 12, 20, 10, 18, 16, 7, 1, 13, 11, 19, 9, 17, 15, 6)),
    (5,768,(0, 3, 2, 16, 5, 12, 10, 18, 4, 11, 9, 17, 8, 14, 13, 19, 1, 7, 6, 15)),
    (5,896,(0, 3, 6, 16, 5, 15, 9, 12, 4, 14, 8, 11, 7, 10, 13, 17, 1, 2)),
    (5,960,(0, 5, 4, 11, 3, 10, 8, 15, 2, 9, 7, 14, 6, 13, 12, 16, 1)),
    (5,224,(0, 7, 6, 12, 3, 11, 9, 14, 2, 10, 8, 13, 1, 5, 4)),
    (5,160,(4, 17, 3, 9, 2, 10, 8, 16, 1, 11, 7, 15, 0, 12, 6, 14, 5, 13)),
    (5,736,(1, 10, 9, 11, 3, 13, 12, 8, 2, 7, 6, 5, 0, 4)),
    (5,672,(0, 9, 4, 10, 3, 11, 15, 14, 2, 13, 6, 8, 1, 12, 5, 7)),
    (5,432,(0, 9, 4, 13, 3, 12, 6, 8, 2, 11, 1, 10, 5, 7)),
    (5,368,(0, 5, 4, 12, 6, 8, 7, 11, 3, 10, 2, 9, 1)),
    (5,496,(0, 8, 6, 10, 5, 9, 4, 11, 1, 7, 2, 3)),
    (5,504,(0, 6, 5, 10, 4, 9, 8, 7, 2, 1, 3)),
    (5,236,(10, 9, 8, 4, 7, 3, 6, 2, 5, 1, 0)),
    (3,0,(0, 4, 3, 12, 2, 11, 8, 17, 13, 39, 30, 38, 29, 21, 36, 9, 28, 37, 20, 24, 34, 43, 19, 49, 48, 46, 6, 26, 23, 32, 42, 47, 45, 41, 44, 40, 1, 10, 7, 16, 5, 15, 14, 18, 27, 25, 35, 22, 33, 31)),
    (3,4,(0, 19, 2, 13, 1, 12, 8, 7, 30, 6, 29, 4, 17, 11, 28, 24, 26, 31, 3, 16, 23, 18, 5, 10, 15, 9, 14, 27, 25, 20, 22, 21)),
    (3,6,(0, 5, 4, 13, 1, 10, 22, 19, 9, 8, 18, 7, 12, 17, 2, 3, 21, 20, 16, 6, 23, 15, 14, 11)),
    (1,0,(0, 2, 5, 7, 1, 4, 8, 10, 3, 6, 9, 11)),
)

def triangle(g):
    return any(g[i][j]and g[i][k]and g[j][k]for i,j,k in choose(range(len(g)),3))
def inner(g,x):
    return sum(g[x[i]][x[j]]<<(j*(j-1)//2+i) for j in range(len(x))for i in range(j))
def flag(g,x,y):
    return (inner(g,y)<<(len(x)*len(y)))+sum(g[i][j]<<(len(x)*b+a)for a,i in enumerate(x)for b,j in enumerate(y))
def coordinate_space(r,key,order):
    k=(7-r)//2
    n=r+k
    x=tuple(range(r))
    free=range(r,n)
    size=2**(k*r+k*(k-1)//2)
    canonical={}
    for mask in range(size):
        g=[[0]*n for _ in range(n)]
        for i,j in choose(range(n),2):
            pos=(j*(j-1)//2+i if j<r else (j-r)*r+i if i<r else k*r+(j-r)*(j-r-1)//2+i-r)
            g[i][j]=g[j][i]=((key if j<r else mask)>>pos)&1
        assert inner(g,x)==key and flag(g,x,free)==mask
        if not triangle(g):
            canonical[mask]=min(flag(g,x,y)for y in permutations(free))
    orbits=sorted(set(canonical.values()))
    dim=len(orbits)
    assert sorted(order)==list(range(dim))
    codes={m:orbits.index(v)for m,v in canonical.items()}
    reorder={m:order[i]for m,i in codes.items()}
    return size,codes,reorder
def spaces():
    assert len({(r,key)for r,key,v in COORDINATES})==18
    return {(r,key):(t,*coordinate_space(r,key,v)) for t,(r,key,v)in enumerate(COORDINATES)}

def book():
    s=(S/'HostData/Plain7.lean').read_text('utf8')
    data=int(re.search(r'def book7 : Book := ⟨107,(0x[0-9a-fA-F]+)',s)[1],16)
    return [(data>>(72*i))%2**72 for i in range(107)]
def raw(tags,blocks):
    ps=list(permutations(range(7)))
    assert len(ps)==5040
    for j,m in enumerate(book()):
        g=[[(m>>(8*a+b))&1 for b in range(7)]for a in range(7)]
        assert not triangle(g)and all(not g[i][i]for i in range(7))and all(g[i][j]==g[j][i]for i,j in choose(range(7),2))
        cost=0
        for perm in ps:
            for r,k in ((1,3),(3,2),(5,1)):
                x=perm[:r];d=tags.get((r,inner(g,x)))
                if not d:continue
                t,_,codes,ix=d
                i=ix[flag(g,x,perm[r:r+k])]
                z=ix[flag(g,x,perm[r+k:])]
                cost+=blocks[t]['matrix'][i][z]
        yield cost
def make(blocks,tags):
    assert len(blocks)==18
    for (r,key),(t,size,codes,ix)in tags.items():
        b=blocks[t];n=b['n'];v=COORDINATES[t][2]
        assert b['id']==t+1 and r==b['roots'] and n==len(v)
        m=b['matrix'];f=b['factors']
        assert len(m)==len(f)==n and all(len(row)==n for row in m+f)
        assert all(m[i][j]==sum(row[i]*row[j]for row in f)for i in range(n)for j in range(n))
        # Both rows and columns follow the generated sorted orbit order.
        # Codes not represented by triangle-free flags are unreachable.
        payload=bytearray().join(q.to_bytes(2,'little')for q in (n,key,size))
        payload.extend(codes.get(i,0)for i in range(size))
        payload.extend(signed(m[i][j]for i in v for j in v))
        payload.extend(signed(row[i]for i in v for row in f))
        yield f'block{t+1:02}.bin',bytes(payload)
def signed(xs):
    return b''.join((2*x if x>=0 else -2*x-1).to_bytes(8,'little')for x in xs)

def main():
    g=json.loads(D.read_text('utf8'))
    tags=spaces()
    assert g['scale']==36*10**14
    payloads=dict(make(g['blocks'],tags))
    payloads['costs.bin']=signed(g['costs'])
    assert len(g['costs'])==107
    if len(sys.argv)>1:
        assert len(sys.argv)==3 and sys.argv[1]=='--historical'
        sys.path.insert(0,str(Z))
        import emit_balance_gram_probe as e
        table,match,entries=e.proof(Path(sys.argv[2]))
        assert table=={k:(t,ix,len(set(codes.values())))for k,(t,size,codes,ix)in tags.items()}
        for h,row in enumerate(entries):
            total=sum(x*g['blocks'][t]['matrix'][a][b]for(t,a,b),x in row.items())
            assert total==g['costs'][match[h][0]]
        print('Reconstructed all symmetrized products and original block permutations')
    assert list(raw(tags,g['blocks']))==g['costs']
    print('Exact Gram factors and 107 weighted totals checked')
    H.mkdir(exist_ok=True,parents=True)
    for name,p in payloads.items():
        dest=H/name
        if not dest.exists()or dest.read_bytes()!=p:dest.write_bytes(p)
        print(name,len(p),hashlib.sha256(p).hexdigest())
if __name__=='__main__':main()
