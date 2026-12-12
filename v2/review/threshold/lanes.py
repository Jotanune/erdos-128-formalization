"""Independent exact reconstruction of both host catalogues and the six signed programs.

Run python -I -S -B lanes.py FORMAL_SRC CERTIFICATE_DIRECTORY
where FORMAL_SRC contains Bound23, HostData, data and CERTIFICATE_DIRECTORY
contains erdos128-23-1000-certificates.zip and supplement. The program writes
one JSON record to standard output. No production verifier is imported.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import gcd, lcm, prod
from pathlib import Path
from zipfile import ZipFile
import gzip, json, os, re, struct, sys

if not __debug__ or sys.flags.optimize:
    raise RuntimeError("Run with assertions enabled")
if len(sys.argv)!=3:
    raise SystemExit(__doc__)
S=Path(sys.argv[1])
P=Path(sys.argv[2])
U=P/'supplement'
T=U/'terms'
Z=P/'erdos128-23-1000-certificates.zip'
H=lambda b: sha256(b).hexdigest()
raw=lambda v: json.dumps(v,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
L=lambda s:(S/(s+'.lean')).read_text(encoding="utf-8")
def nat(bs): return int.from_bytes(bs, 'little')
def pin(f):
    with open(f,'rb') as h:
        return __import__('hashlib').file_digest(h,'sha256').hexdigest()
def tab(z,key):
    b=z.read(key)
    return json.loads(gzip.decompress(b) if key.endswith('.gz') else b)
def pick(a,path):
    for k in path.split('/')[1:]:
        k=k.replace('~1','/').replace('~0','~')
        a=a[int(k)] if isinstance(a,list) else a[k]
    return a
def it(n): return range(n)
def edge(g,i,j): return (g[i]>>j)&1
def topairs(g): return sum(edge(g,i,j)<<k for k,(i,j) in enumerate(combinations(it(len(g)),2)))
def induced(g,t):
    return tuple(sum(edge(g,i,j)<<b for b,j in enumerate(t)) for i in t)
def check(g):
    n=len(g)
    assert all(x<1<<n and not edge(g,i,i) for i,x in enumerate(g))
    for i,j in combinations(it(n),2):
        assert edge(g,i,j)==edge(g,j,i)
        assert not edge(g,i,j) or not (g[i]&g[j])
@lru_cache(maxsize=90000)
def canon(g):
    """Sort by the degree and neighbour degrees, then minimise over ties."""
    n=len(g)
    deg=tuple(map(int.bit_count,g))
    cells=defaultdict(list)
    for i in it(n):
        cells[(deg[i],tuple(sorted(deg[j] for j in it(n) if edge(g,i,j))))].append(i)
    choices=[]
    for k,a in sorted(cells.items()):
        # Equal rows are interchangeable as simultaneous columns and rows.
        twins=defaultdict(list)
        for i in a: twins[g[i]].append(i)
        choices.append([sum(p,()) for p in permutations(tuple(tuple(w) for w in twins.values()))])
    return min(induced(g,sum(pi,())) for pi in product(*choices))
def generate():
    pools=[{()}]
    counts=[]
    extensions=[]
    for m in it(8):
        new=set()
        c=0
        for g in pools[-1]:
            for t in it(1<<m):
                if any((t>>i)&1 and g[i]&t for i in it(m)): continue
                h=tuple(x+(((t>>i)&1)<<m) for i,x in enumerate(g))+(t,)
                check(h)
                new.add(canon(h))
                c+=1
        pools.append(new)
        counts.append(len(new))
        extensions.append(c)
    assert counts==[1,2,3,7,14,38,107,410]
    return pools,dict(counts=counts,extensions=extensions)
def catalogue(n,card,name):
    text=L('HostData/'+name)
    rows=re.findall(r'def book(\d+) : Book := ⟨(\d+),0x([0-9a-f]+)⟩',text)
    [(a,b,word)]=rows
    assert (int(a),int(b))==(n,card)
    bs=int(word,16).to_bytes(9*card,'little')
    graphs=[]
    for k in it(card):
        g=tuple(bs[9*k:9*k+n])
        assert not any(bs[9*k+n:9*k+9])
        check(g)
        graphs.append(g)
    return graphs
def labels(graphs,pool):
    inv={canon(g):j for j,g in enumerate(graphs)}
    assert len(inv)==len(graphs) and set(inv)==pool
    return inv

def root_six(z):
    all6=tab(z,"CODEX_NATIVE_RESEARCH/density/S42/types.json.gz")
    graphs=[]
    assert len(all6)==38
    for j,x in enumerate(all6):
        assert x["tid"]==j
        g=[0]*6
        for (u,v),b in zip(combinations(it(6),2),x["edges"],strict=True):
            assert b in (0,1)
            g[u]+=b<<v
            g[v]+=b<<u
        check(g)
        graphs.append(tuple(g))
    return graphs

def analyze(z):
    pools,report=generate()
    six=root_six(z)
    seven=catalogue(7,107,'Plain7')
    eight=catalogue(8,410,'EightBase')
    index={k:labels(gg,pools[k]) for k,gg in [(6,six),(7,seven),(8,eight)]}
    codes=[topairs(g) for g in eight]
    assert codes==tab(z,"CODEX_NATIVE_RESEARCH/density/S43/replay.json")['catalogue']
    report["codes8_sha256"]=H(raw(codes))
    report["codes7_sha256"]=H(raw([topairs(g) for g in seven]))
    e=[v.bit_count() for v in codes]
    M=[[0]*410 for _ in six]
    E=[[0]*410 for _ in six]
    D=[[0]*410 for _ in seven]
    disjoint=[]
    for j,g in enumerate(eight):
        keep=lambda t:tuple(b for b in it(8) if b not in t)
        for a in it(8):
            D[index[7][canon(induced(g,keep([a]))) ]][j]+=1
        pairs=list(combinations(it(8),2))
        edges=[(a,b) for a,b in pairs if edge(g,a,b)]
        for a,b in pairs:
            k=index[6][canon(induced(g,keep([a,b])))]
            M[k][j]+=1
            E[k][j]+=edge(g,a,b)
        assert sum(d[j] for d in D)==8
        assert sum(b[j] for b in M)==28
        assert sum(b[j] for b in E)==e[j]
        s=sum(len({a,b,u,v})==4 for a,b in edges for u,v in edges)
        assert s==e[j]*(e[j]-1)-sum(x.bit_count()*(x.bit_count()-1) for x in g)
        disjoint.append(s)
    assert all(sum(d)>0 for d in D) and all(sum(d)>0 for d in M)
    report["deletions_8_to_7"]=sum(map(sum,D))
    report["deletions_8_to_6"]=sum(map(sum,M))
    report["deletions_sha256"]=H(raw([D,M,E,disjoint]))
    # Direct iid counts. Input is a 5-cycle with one zero-mass vertex.
    cycle=tuple((1<<((i-1)%5))|(1<<((i+1)%5)) for i in it(5))
    check(cycle)
    weights=(0,1,2,1,3)
    sample={}
    for n in (6,7,8):
        cnt=[0]*len(index[n])
        for t in product(range(1,5),repeat=n):
            # Weight zero at the remaining vertex. Repetitions are essential.
            mass=prod(weights[i] for i in t)
            k=index[n][canon(induced(cycle,t))]
            cnt[k]+=mass
        assert sum(cnt)==7**n
        sample[n]=cnt
    def dot(u,v): return sum(a*b for a,b in zip(u,v,strict=True))
    assert [dot(d,sample[8]) for d in D]==[8*7*t for t in sample[7]]
    assert [dot(d,sample[8]) for d in M]==[28*49*t for t in sample[6]]
    rho=sum(weights[i]*weights[j]*edge(cycle,i,j) for i in it(5) for j in it(5))
    assert [dot(d,sample[8]) for d in E]==[28*rho*t for t in sample[6]]
    assert dot(disjoint,sample[8])==420*7**4*rho*rho
    report["iid_test"]={"masses":weights,"rho":str(Q(rho,49)),"distribution_sha256":H(raw(sample))}
    return report,e,M,E,disjoint

def guards(lo,hi,M,E,e,disjoint):
    t=lcm(lo.denominator,hi.denominator)
    u,v=int(t*lo),int(t*hi)
    assert u<v
    basis=[]
    for m,k in zip(M,E,strict=True):
        basis.append([t*b-u*a for a,b in zip(m,k,strict=True)])
        basis.append([v*a-t*b for a,b in zip(m,k,strict=True)])
    basis.append([15*(u+v)*t*i-420*u*v-t*t*d for i,d in zip(e,disjoint,strict=True)])
    return basis,v-u

def parse_batch(path):
    b=path.read_bytes()
    i=0
    def chunk():
        nonlocal i
        assert i+2<=len(b)
        size=nat(b[i:i+2])
        i+=2
        i+=size
        assert i<=len(b)
        return b[i-size:i]
    assert nat(chunk())==23003
    for _ in it(nat(chunk())):
        yield (*(nat(chunk()) for _ in it(5)),chunk())
    assert len(b)==i

def row_info(text,pid,nodes):
    [(name,l,h,name2,a,b,s,shift)]=re.findall(r'def slab.*?"(\w+)",([^,]+),([^⟩]+)⟩,⟨"(\w+)",([^,]+),([^⟩]+)⟩,(-?\d+),(-?\d+),panel⟩',text)
    assert name==pid==name2
    path = ''.join(f'if i = {k} then row{k} else ' for k in it(nodes-1))+f'row{nodes-1}'
    assert f'def panel : Panel := ⟨{nodes},410,128,10^30,fun i => {path}⟩' in text
    assert 'theorem certified : slab.test = true := by decide +kernel' in text
    return [l,h],[a,b],int(s),int(shift)
D=10**30
fixed=['Lower','West','Central','UpperA','UpperB','Tail']
endpoints=list(map(Q,['23/125','2617/10000','59/200','157107/500000','15763/50000','3197/10000','1/2']))
groups=['objective','guard','link','gram','price']
def program(m,idx,z,PX,e,M,E,disjoint):
    letter='ABCDEF'[idx]
    name=fixed[idx]
    nodes=3 if idx<2 else 2
    n=410*nodes
    assert (m['program'],m['nodes'],m['length'])==(letter,nodes,n)
    path=T/(letter+'.jsonl.gz')
    assert pin(path)==m['gzip_sha256']
    count=m['rows']
    assert count==[3689,3531,340,2069,1745,1634][idx] and count<=16384
    text=L('Bound23/'+name)
    support,active,obj,shift=row_info(text,name,nodes)
    assert support==m['support'] and active==m['excluded'] and obj==m['a']==[-1,0,0,1,1,0][idx]
    lo,hi=map(Q,support)
    a,b=map(Q,active)
    assert lo<=a<b<=hi and [a,b]==endpoints[idx:idx+2]
    assert shift==D*min(a*obj,b*obj)
    assert 0<hi-lo
    for rho in [a,b,lo,hi,(a+b)/2]:
        y=(rho-lo)/(hi-lo)
        coeff=[(1-y)**2,2*y*(1-y),y*y] if nodes==3 else [1-y,y]
        assert min(coeff)>=0 and sum(coeff)==1
    panel=pick(tab(z,m['file']),m['pointer'])
    assert H(raw(panel))==m['table_sha256']
    file_sha=H(z.read(m['file']))
    assert f"Source {'/'.join(m['file'].split('/')[-2:])}, SHA256 {file_sha}." in text
    assert (file_sha==m['table_sha256'])==(letter not in 'CF')
    if letter=='C':
        assert z.read(m['file'])==raw(panel)+b'\n'
    if letter=='F':
        assert m['pointer']=='/regions/0/upper'
    assert len(panel)==nodes and all(len(row)==410 for row in panel)
    entries=re.findall(r'def row(\d+) : Line := ⟨0x([0-9a-f]+),(\d+),(\d+)⟩',text)
    assert len(entries)==nodes
    gaps=[]
    for j,(node,data,gap,k) in enumerate(entries):
        assert int(node)==j
        p=int(data,16).to_bytes(410*16,'little')
        centered=[nat(p[i:i+16])-(1<<127) for i in range(0,len(p),16)]
        assert all(x<0 for x in centered)
        assert [x+shift for x in centered]==panel[j]
        assert max(centered)==centered[int(k)]==-int(gap)
        gaps.append((int(gap),int(k)))
    assert min(gaps)[0]==m['minimum_gap'] and shift-m['peak']==m['minimum_gap']
    fee=PX['index']
    assert fee['program']==letter and len(PX['prices'])==m['prices']
    rawcert=tab(z,fee['source'])
    factors=[pick(rawcert,item['pointer']) for item in fee['basis']]
    assert len(factors)==nodes
    eta=pick(rawcert,fee['link_pointer'])
    if letter=='C': eta=[eta]
    assert len(eta)==nodes-1
    vals,delta=guards(lo,hi,M,E,e,disjoint)
    ledger=L('Bound23/Ledger'+letter)
    expected=[f'{letter}{k:04d}' for k in range(0,count,100)]
    assert [p.stem for p in sorted((S/'data/terms').glob(letter+'*.bin'))]==expected
    for suffix in ['entries','total','ok']:
        assert re.findall(r'([A-F]\d{4})\.'+suffix+r'\b',ledger)==expected
    assert f'theorem check : comparison {name}.slab {n} {count} total = true := by decide +kernel' in ledger
    running=[0]*n
    bits=sha256()
    binc=sha256()
    stats=Counter()
    seen=set()
    with gzip.open(path,'rb') as data:
        for i,batch in enumerate(expected):
            path0=S/'data/terms'/(batch+'.bin')
            binc.update(bytes.fromhex(pin(path0)))
            source=L('Bound23/Terms/'+batch)
            assert 'termsData% "data/terms/'+batch+'.bin"' in source
            batchsize=min(100,count-100*i)
            assert f'inspect {n} {batchsize} total entries = true := by decide +kernel' in source
            [literal]=re.findall(r'def total : ℕ := 0x([0-9a-f]+)',source)
            total=int(literal,16).to_bytes(52*n,'little')
            sub=[0]*n
            numrows=0
            for g,ident,neg,num,den,word in parse_batch(path0):
                numrows+=1
                ln=data.readline()
                bits.update(ln)
                x=json.loads(ln)
                assert neg in (0,1)
                u=(-num if neg else num)
                kind=groups[g]
                assert (kind,ident,u,den)==(x['kind'],x['id'],x['num'],x['den'])
                tag=(kind,x.get("node"),ident)
                assert tag not in seen
                seen.add(tag)
                stats[kind]+=1
                v=x['v']
                placements=set(x['nodes'])
                assert len(v)==n and gcd(*v)==1 and gcd(num,den)==1
                assert placements<=set(it(nodes)) and all((j//410 in placements) or y==0 for j,y in enumerate(v))
                cost=x['fee']
                if g==0:
                    assert ident==0 and v==e*nodes and u==obj==cost and den==28
                if g in (1,4):
                    assert u>0 and u*10**14*max(map(abs,v))==cost*den
                if g in (1,2,3):
                    j=x['node']
                    assert placements==({j,j+1} if g==2 else {j})
                    if g==1:
                        h=vals[ident]
                        d=gcd(*h)
                        assert v[j*410:j*410+410]==[a//d for a in h]
                        assert cost==factors[j]['weights'][ident]
                    if g==2:
                        assert cost==eta[j][ident] and cost!=0
                        h=[(nodes-1-j)*t for t in vals[2*ident]]+[-(j+1)*t for t in vals[2*ident+1]]
                        d=gcd(*h)
                        assert v[j*410:j*410+820]==[a//d for a in h]
                        assert u*28*delta*10**18==den*d*cost
                    if g==3:
                        f=factors[j]['factors'][ident]
                        assert cost==1 and num>0 and u>0 and num*40320*10**20%den==0
                        assert H(raw(f))==x['factor_sha256'] and len(f)==x['squares']
                        stats['squares']+=len(f)
                if g==4:
                    price=PX['prices'][ident]
                    assert (cost,x['family'],x['key'])==(price['rate'],price['family'],price['key'])
                assert 0<den<2**292 and num>0
                t=num*D
                assert (1<<114)*den+(1<<247)*t<1<<413
                assert (1<<116)*den<1<<413 and (1<<248)*t<1<<413
                assert len(word)<=n*52
                # Check signed ceilings cell by cell, independent of the packed
                # multiplication and subtraction in the Lean row test.
                negative=zero=roundings=negative_roundings=0
                for j,(p,q) in enumerate(struct.iter_unpack('<31s21s',word.ljust(52*n,b'\0'))):
                    x0=(1<<247)-nat(p)
                    y0=nat(q)
                    assert 0<=y0<1<<116
                    assert x0==(-v[j] if neg else v[j])
                    w=u*D*v[j]
                    y=y0-(1<<114)
                    assert y==-((-w)//den) and (y-1)*den<w<=y*den
                    sub[j]+=y0
                    negative+=(w<0)
                    zero+=(w==0)
                    roundings+=(w!=y*den)
                    negative_roundings+=(w<0 and w!=y*den)
                stats['negative_inputs']+=negative
                stats['zero_inputs']+=zero
                stats['ceilings']+=n
                stats['rounding_nonintegral']+=roundings
                stats['negative_nonintegral']+=negative_roundings
            assert numrows==batchsize
            for j,s in enumerate(sub):
                assert 0<=s<1<<416 and s==nat(total[52*j:52*j+52])
                running[j]+=s-(batchsize<<114)
        assert not data.read(1)
    assert bits.hexdigest()==m["lines_sha256"]
    assert sum(stats[k] for k in groups)==count and stats['price']==m['prices']
    assert (stats['guard'],stats['gram'],stats['link'],stats['objective'])==(77*nodes,48*nodes,38*(nodes-1),abs(obj))
    assert stats['ceilings']==n*count and running==sum(panel,[])
    return dict(program=letter,rows=count,batches=len(expected),support=support,active=active,a=obj,shift=shift,
                minimum_gap=min(gaps)[0],peak=max(running),node_gaps_and_hosts=gaps,
                table_sha256=H(raw(panel)),source_file_sha256=file_sha,stream_sha256=bits.hexdigest(),groups_and_cells=dict(stats),
                batches_sha256_of_concatenated_binary_digests=binc.hexdigest(),
                panel_source_sha256=H(text.encode()),ledger_source_sha256=H(ledger.encode()))
def run():
    assert pin(Z)=='da1a87343366cb4d408a7a4573dd40cf4346132ce63f4768db75cff23d51a259'
    hdr=json.loads((T/'summands.json').read_bytes())
    assert hdr['schema']==1 and hdr['total_rows']==13008 and hdr['scale']==D
    bs=gzip.decompress((U/'prices.json.gz').read_bytes())
    assert H(bs)==hdr['census_sha256']
    pricing=json.loads(bs)
    assert len(pricing['programs'])==len(hdr['programs'])==6
    terms=re.findall(r'⟨(\w+)\.slab,Ledger([A-F])\.entries⟩',L('Bound23/SumAll'))
    assert terms==list(zip(fixed,'ABCDEF',strict=True))
    assert '['+', '.join(k+'.slab' for k in fixed)+']' in L('Bound23/Six')
    report={"script_sha256":pin(Path(__file__)),"zip_sha256":pin(Z),
            "metadata_sha256":pin(T/'summands.json'),"programs":[]}
    counts=Counter()
    with ZipFile(Z) as z:
        catalogue_report,e,M,E,disjoint=analyze(z)
        report['catalogues']=catalogue_report
        for i,m in enumerate(hdr['programs']):
            w=program(m,i,z,pricing['programs'][i],e,M,E,disjoint)
            counts.update(w['groups_and_cells'])
            report['programs'].append(w)
            print("Checked",m['program'],file=sys.stderr,flush=True)
    assert [counts[k] for k in groups]==[3,1078,304,672,10951] and counts['squares']==23660
    report['totals']=dict(counts)
    report["coordinates"]=sum(len(x['node_gaps_and_hosts'])*410 for x in report['programs'])
    assert report['coordinates']==5740
    print(json.dumps(report,indent=2,sort_keys=True))
if __name__=="__main__":
    run()

