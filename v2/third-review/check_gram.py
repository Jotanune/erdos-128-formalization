"""Independent factor and permutation check for the even Gram charges.

This program enumerates root orders and split wings without using the
permutation table of the Lean checker. It also checks that table separately.
No executable code is loaded from the project. Pure integer arithmetic.
"""
from pathlib import Path
import argparse,collections,hashlib,itertools,math,os,struct,json,gzip,re
for z in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[z]='1'
U=40320*10**20
B=1<<96
def digest(b):return hashlib.sha256(b).hexdigest()
def fail_if(b,*detail):
    if b:raise ValueError(detail)
def entries(supp):
    d={}
    for start,name in zip([0,3,6,8,10,12],'ABCDEF',strict=True):
        for t in map(json.loads,gzip.open(supp/'terms'/(name+'.jsonl.gz'))):
            if t['kind']!='gram':continue
            i=t['id']; p=t['node']; q=t['num']*U
            fail_if((i,p+start)in d or not(0<=i<48 and 0<=p<(3 if start<6 else 2)),'position',name,i,p)
            fail_if(t['den']<=0 or q%t['den'] or q<=0,'factor',name,i,p)
            v=t['v'];fail_if(any(v[:410*p]+v[410*p+410:]),'out of range',name,i,p)
            d[i,p+start]=(t['factor_sha256'],t['squares'],[x*(q//t['den'])for x in v[410*p:410*p+410]])
    fail_if(len(d)!=48*14,'missing terms')
    return d

def at(blob,step):
    return [int.from_bytes(blob[j:j+step],'little')for j in range(0,len(blob),step)]
def mul(a,b):
    if hasattr(math,'sumprod'):return math.sumprod(a,b)
    return sum(x*y for x,y in zip(a,b))
def factors(src,terms):
    kernels={r:{}for r in(0,2,4,6)}
    allcells=0;products=0;meter=hashlib.sha256()
    for i in range(48):
        roots=0 if i==0 else 2 if i<3 else 4 if i<10 else 6
        buf=(src/f'data/even/k{i}.bin').read_bytes()
        raw=(src/f'data/even/f{i}.bin').read_bytes()
        meter.update(buf);meter.update(raw)
        n,key,offset=struct.unpack_from('<HHH',buf)
        tag=buf[6:6+offset];table=buf[6+offset:]
        fail_if(n==0 or len(table)!=224*n*n or len(raw)!=6*n*n*14 or
            key in kernels[roots]or key>=1<<(roots*(roots-1)//2),'shape',i)
        coeff=[x//2 if not(x&1)else -x//2 for x in at(raw,6)]
        data=at(table,16)
        actual=[]
        for p in range(14):
            vectors=[coeff[j:j+n]for j in range(p*n*n,(p+1)*n*n,n)]
            sha,count,_=terms[i,p]
            fail_if(count!=n or digest(json.dumps(list(zip(*vectors)),separators=(',',':')).encode())!=sha,'factor digest',i,p)
            gram=[mul(l,r)for l in vectors for r in vectors]
            fail_if(any(abs(z)>B for z in gram)or [v-B for v in data[p::14]]!=gram,'Gram entry',i,p)
            actual.append(gram)
            allcells+=n*n;products+=n**3
        kernels[roots][key]=(i,n,tag,actual)
    return kernels,allcells,products,meter.hexdigest()
def orders(src):
    z=(src/'data/even/perms.bin').read_bytes()
    codes=at(z,8)
    perms=[]
    for x in codes:
        p=tuple((x>>(11+3*j))&7 for j in range(8))
        fail_if(any((x>>(35+3*p[j]))&7!=j for j in range(8)),'inverse',p)
        perms.append(p)
    fail_if(len(perms)!=40320 or set(perms)!=set(itertools.permutations(range(8))) or perms!=sorted(perms,key=lambda v:v[::-1]),'permutation file')
    return digest(z)

def hosts(src):
    code=(src/'HostData/EightBase.lean').read_text(encoding='utf-8-sig')
    x=int(re.search(r'def book8 : Book := ⟨410,0x([0-9a-fA-F]+)',code).group(1),16)
    for k in range(410):
        g=[[(x>>(k*72+i*8+j))&1 for j in range(8)]for i in range(8)]
        fail_if(any(g[i][i]or any(g[i][j]!=g[j][i]or g[i][j]and any(a*b for a,b in zip(g[i],g[j]))for j in range(8))for i in range(8)),'invalid template',k)
        yield g

V=tuple(range(8))
def inner(E,v):
    return sum(E[v[i]][v[j]]<<(j*(j-1)//2+i) for j in range(1,len(v)) for i in range(j))

# Split an ordered permutation into its roots and an unordered partition
# of the remaining vertices into two wings. Keep the least free position
# in the first wing and double the weight, using the checked symmetry.
def grouped_orders():
    out={}
    for k in range(1,5):
        sets={}
        for tail in itertools.combinations(V,2*k):
            partitions=[]
            for rest in itertools.combinations(tail[1:],k-1):
                a=(tail[0],)+rest; b=tuple(x for x in tail if x not in a)
                partitions.append((list(itertools.permutations(a)),list(itertools.permutations(b))))
            sets[tail]=partitions
        r=8-2*k
        out[r]=[(v,sets[tuple(y for y in V if y not in v)])for v in itertools.permutations(V,r)]
        fail_if(sum(2*len(x)*len(y)for _,parts in out[r]for x,y in parts)!=40320,'splitting')
    return out

def run(g,ker,groups):
    weights=[collections.Counter() for _ in range(48)]
    for r in (0,2,4,6):
        lookup=ker[r]
        for roots,parts in groups[r]:
            key=inner(g,roots)
            if key not in lookup:continue
            i,d,T,_=lookup[key]
            def wing(U):
                m=inner(g,U)<<(r*len(U))
                for j,u in enumerate(U):
                    row=g[u]
                    for h,v in enumerate(roots):
                        m|=row[v]<<(r*j+h)
                return T[m]%d if m<len(T)else 0
            acc=weights[i]
            for first,last in parts:
                # A position is not required to have a distinct vertex image.
                # This enumeration concerns the slots of the finite template.
                if r>=4:
                    for a in first:
                        x=wing(a)
                        for b in last:
                            y=wing(b)
                            acc[x*d+y]+=2
                else:
                    L=collections.Counter(map(wing,first))
                    R=collections.Counter(map(wing,last))
                    for x,l in L.items():
                        for y,u in R.items():acc[x*d+y]+=2*l*u
    return weights

def audit(src,supp):
    terms=entries(supp)
    code=orders(src)
    ker,cells,prod,key=factors(src,terms)
    print('factor cells',cells,'integer products',prod,flush=True)
    raw=(src/'data/even/targets.bin').read_bytes()
    fail_if(len(raw)!=410*224,'targets')
    totals=at(raw,16)
    groups=grouped_orders()
    seen=[0]*48
    for host,g in enumerate(hosts(src)):
        costs=[0]*14
        by=run(g,ker,groups)
        for table in ker.values():
            for i,n,tag,data in table.values():
                seen[i]+=sum(by[i].values())
                for p,vec in enumerate(data):
                    ans=sum(c*vec[j]for j,c in by[i].items())
                    fail_if(ans!=terms[i,p][2][host],'individual term',host,i,p,ans,terms[i,p][2][host])
                    costs[p]+=ans
        fail_if([z-161280*B for z in totals[14*host:14*host+14]]!=costs,'merged host',host)
        if host%50==0:print('host',host,flush=True)
    return dict(templates=410,permutations=40320,split_orders=410*40320*4,
      term_count=672,individual_host_identities=672*410,merged_host_identities=14*410,
      factor_cells=cells,scalar_products=prod,occurrences_by_type=seen,
      permutations_sha256=code,matrices_sha256=key,host_targets_sha256=digest(raw))
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--source',type=Path,required=True)
    args.add_argument('--supplement',type=Path,required=True)
    args.add_argument('--output',type=Path)
    opt=args.parse_args()
    result=audit(opt.source,opt.supplement)
    blob=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
    if opt.output:opt.output.write_bytes(blob)
    print(digest(blob))
