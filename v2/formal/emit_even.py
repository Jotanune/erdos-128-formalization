"""Reproduce the even-root tables and compare all 672 Gram summands separately.
No optimizer, external process or random choices. Inputs may also be provided
as explicit paths to the certificate ZIP and the supplemental term directory.
Lean uses arbitrary label maps, proves each factorization and sums the
literal permutations of the covered host table. This script uses unordered
extensions, inverse root maps and symmetry multiplicities independently.
"""
import os
for env in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[env]='1'
from pathlib import Path
import math,collections,hashlib,time,gzip,zipfile,functools,json,itertools,struct,re,sys
D=Path(__file__).resolve().parent
data=D/'src/data/even'
data.mkdir(exist_ok=True,parents=True)
base=D.parent/'review/public'
if not __debug__: raise RuntimeError('Assertions required')
def write(f,x):
    if not f.exists() or f.read_bytes()!=x:f.write_bytes(x)
def h(x):return hashlib.sha256(x).hexdigest()
def sha(p):return h(p.read_bytes())
def s(x):return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()
def unsigned(x,n):return x.to_bytes(n,'little')
def zig(x):return 2*x if x>=0 else -2*x-1
def pack(xs):return sum(x<<i for i,x in enumerate(xs))
def lane(xs,pad):
    assert len(xs)==14 and all(0<=pad+x<1<<128 for x in xs)
    return b''.join(unsigned(x+pad,16) for x in xs)
def rawbits(A,seq):
    return pack(A[i][j] for i,j in itertools.combinations(seq,2))
def rawgraph(code,n):
    A=[[0]*n for _ in range(n)]
    for bit,(i,j) in enumerate(itertools.combinations(range(n),2)):A[i][j]=A[j][i]=code>>bit&1
    return A
def prefix(A,seq):
    return pack(A[seq[i]][seq[j]] for j in range(len(seq)) for i in range(j))
def feature(A,r,u):
    return pack(itertools.chain((A[i][j]for j in u for i in r),
        (A[u[i]][u[j]]for j in range(len(u))for i in range(j))))
def triangle(A):return any(A[i][j] and A[i][k] and A[j][k] for i,j,k in itertools.combinations(range(len(A)),3))
def canonical(A):
    d=list(map(sum,A))
    parts=collections.defaultdict(list)
    for i,line in enumerate(A):
        parts[d[i],tuple(sorted(d[j]for j,b in enumerate(line)if b))].append(i)
    choices=[itertools.permutations(vertices)for key,vertices in sorted(parts.items())]
    return min(rawbits(A,tuple(itertools.chain(*group)))for group in itertools.product(*choices))
def flags(code,r):
    k=(8-r)//2
    labels=[]
    for t in range(1<<(r*k+k*(k-1)//2)):
        A=[a+[0]*k for a in rawgraph(code,r)]+[[0]*(r+k)for _ in range(k)]
        for bit,(i,j) in enumerate((i,j)for j in range(r,r+k)for i in range(r)):A[i][j]=A[j][i]=t>>bit&1
        for bit,(i,j) in enumerate((i,j)for j in range(r,r+k)for i in range(r,j)):A[i][j]=A[j][i]=t>>(r*k+bit)&1
        assert t==feature(A,range(r),range(r,r+k))
        if triangle(A):labels.append(-1);continue
        def key(seq):return tuple((tuple(A[j][:r]),sum(A[j]))for j in seq)
        labels.append(min((key(seq),rawbits(A,tuple(range(r))+seq))for seq in itertools.permutations(range(r,r+k)))[1])
    ids={c:i for i,c in enumerate(sorted(set(labels)-{-1}))}
    return len(ids),[ids.get(c,0)for c in labels]
def source_tables(packed,kit):
    terms=[];nodes=[];fact=[];nhost=410
    with zipfile.ZipFile(packed) as z:
        def read(p):
            x=z.read(p)
            return json.loads(gzip.decompress(x)if p.endswith('.gz')else x)
        hosts=read('CODEX_NATIVE_RESEARCH/density/S43/replay.json')['catalogue']
        assert len(hosts)==nhost
        book=int(re.search(r'def book8 : Book := ⟨410,0x([a-f0-9A-F]+)',(D/'src/HostData/EightBase.lean').read_text('utf8')).group(1),16)
        for j,c in enumerate(hosts):
            A=rawgraph(c,8)
            assert book>>(72*j)&((1<<72)-1)==pack(itertools.chain(*A))
        cfg=json.loads(gzip.decompress((kit/'prices.json.gz').read_bytes()))
        for i,item in enumerate(cfg['programs']):
            idx=item['index'];q=idx['program'];assert q=='ABCDEF'[i]
            src=read(idx['source'])
            groups=[{}for _ in idx['basis']]
            for g,d in enumerate(idx['basis']):
                x=src
                for k in d['pointer'].split('/')[1:]:x=x[int(k)if isinstance(x,list)else k]
                fact.append(x['factors']);nodes.append(q+str(g))
            with gzip.open(kit/'terms'/(q+'.jsonl.gz'))as handle:
                for line in handle:
                    if b'"gram"' not in line:continue
                    a=json.loads(line)
                    if a['kind']!='gram':continue
                    k=a['node'];n=a['id'];assert n not in groups[k]
                    assert a['factor_sha256']==h(s(fact[len(fact)-len(groups)+k][n]))
                    v=a['v']
                    assert len(v)==nhost*len(groups) and not any(v[:nhost*k]+v[nhost*(k+1):])
                    t=a['num']*40320*10**20
                    assert t>0 and t%a['den']==0
                    groups[k][n]=[x*(t//a['den'])for x in v[nhost*k:nhost*(k+1)]]
            assert all(len(blk)==48 for blk in groups)
            terms.extend(groups)
    assert len(fact)==len(terms)==14
    return hosts,terms,nodes,fact
def main():
    start=time.monotonic()
    packed=Path(sys.argv[1])if len(sys.argv)>1 else base/'erdos128-23-1000-certificates.zip'
    kit=Path(sys.argv[2])if len(sys.argv)>2 else base/'supplement'
    hosts,terms,nodes,fact=source_tables(packed,kit)
    book=[rawgraph(c,8) for c in hosts]
    print('numbered inputs',nodes,flush=True)
    total=[[0]*14 for _ in range(410)]
    blocks=[]
    b=0
    for r in (0,2,4,6):
        k=(8-r)//2
        codes=sorted({canonical(A)for t in range(1<<(r*(r-1)//2))if not triangle(A:=rawgraph(t,r))})
        print('roots, types',r,len(codes),flush=True)
        for c in codes:
            rank,tags=flags(c,r)
            root=rawgraph(c,r)
            packedRoot=prefix(root,range(r))
            assert all(len(bank[b])==rank and all(len(row)==rank for row in bank[b]) for bank in fact)
            cols=[list(zip(*bank[b]))for bank in fact]
            dots={}
            for i in range(rank):
                for j in range(i+1):
                    dot=[sum(x*y for x,y in zip(C[i],C[j],strict=True))for C in cols]
                    assert max(map(abs,dot))<1<<96
                    dots[i,j]=dots[j,i]=dot
            tab=struct.pack('<HHH',rank,packedRoot,len(tags))+bytes(tags)+b''.join(
                lane(dots[i,j],1<<96) for i in range(rank)for j in range(rank))
            fac=b''.join(unsigned(zig(v),6)for C in cols for column in C for v in column)
            write(data/f'k{b}.bin',tab)
            write(data/f'f{b}.bin',fac)
            blocks.append(dict(number=b,roots=r,prefix=packedRoot,dim=rank,flag_table=len(tags),factors_sha256=h(fac),kernel_sha256=h(tab),max_abs_dot=max(abs(x) for v in dots.values()for x in v)))
            blocks[b]['tags']=tags;blocks[b]['dots']=dots
            b+=1
    assert b==48
    for r in (0,2,4,6):
        k=(8-r)//2
        patterns=collections.defaultdict(list)
        for q in blocks:
            if q['roots']!=r:continue
            bits=q['prefix']
            A=[[0]*r for u in range(r)]
            for j in range(r):
                for i in range(j):A[i][j]=A[j][i]=bits>>(j*(j-1)//2+i)&1
            for u in itertools.permutations(range(r)):
                perm=tuple(u.index(i)for i in range(r))
                patterns[prefix(A,u)].append((q['number'],perm))
        plans=[]
        for roots in itertools.combinations(range(8),r):
            ext=tuple(i for i in range(8)if i not in roots)
            pairs=[(u,tuple(i for i in ext if i not in u)) for u in itertools.combinations(ext,k)if u[0]==ext[0]]
            plans.append((roots,pairs))
        m=2*math.factorial(k)**2
        assert sum(len(v)*math.factorial(r)*m for _,v in plans)==40320
        hits=0
        for host,A in enumerate(book):
            histogram=collections.Counter()
            for roots,pairs in plans:
                for j,perm in patterns[prefix(A,roots)]:
                    a=tuple(roots[h] for h in perm)
                    tags=blocks[j]['tags']
                    for u,v in pairs:
                        i,l=tags[feature(A,a,u)],tags[feature(A,a,v)]
                        histogram[j,min(i,l),max(i,l)]+=m
            hits+=len(histogram)
            actual=collections.defaultdict(lambda:[0]*14)
            for (j,i,l),num in histogram.items():
                for ni,x in enumerate(blocks[j]['dots'][i,l]):actual[j][ni]+=num*x
            for q in blocks:
                if q['roots']!=r:continue
                j=q['number']
                for ni,vec in enumerate(terms):
                    a=actual[j][ni]
                    if a!=vec[j][host]:raise ValueError((nodes[ni],j,host,a,vec[j][host]))
                    total[host][ni]+=a
        print('independently checked',r,hits,round(time.monotonic()-start,2),flush=True)
    for b in blocks:
        b.pop('tags');b.pop('dots')
    raw=b''.join(lane(row,40320*4*(1<<96))for row in total)
    write(data/'targets.bin',raw)
    report=dict(way='Literal host orientation, unordered extension subsets and all inverse root maps. Exact multiplicity 2(k!)². Every one of the 672 Gram rows checked before adding by node.',zip_sha256=sha(packed),script_sha256=sha(Path(__file__)),summands={q:sha(kit/'terms'/f'{q}.jsonl.gz')for q in 'ABCDEF'},nodes=nodes,blocks=blocks,ranks=sum(b['dim']for b in blocks)*14,targets_sha256=h(raw),cells=672*410,hosts=410,denominator=40320*10**20)
    assert report['ranks']==23660
    write(data/'index.json',json.dumps(report,indent=2,ensure_ascii=False).encode()+b'\n')
    print('verified',report['cells'],report['ranks'],report['targets_sha256'])
if __name__=='__main__':main()

