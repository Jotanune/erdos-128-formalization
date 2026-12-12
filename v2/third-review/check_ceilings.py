"""Independent exact replay of all charged rows in the six programs.
No imports from the term generator or the verification scripts are used.
The reader compares the JSONL summands, the Lean input words, their checked
subtotals and the signed panel literals. It does not by itself prove the
physical inequalities. Pass --source formal/src and --supplement <directory>.
"""
import argparse, collections, gzip, hashlib, json, os, re
from fractions import Fraction
from pathlib import Path
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'

U=10**30
base=1<<416
centre=1<<114
origin=1<<247
members=('objective','guard','link','gram','price')
slabs=('Lower','West','Central','UpperA','UpperB','Tail')
def check(truth,*info):
    if not truth:raise ValueError(info)
def digest(x):
    return hashlib.sha256(x).hexdigest()
def strict(pairs):
    out=dict(pairs)
    check(len(out)==len(pairs),'nonunique JSON object')
    return out
def actual(path):
    if path.suffix=='.gz':
        with gzip.open(path)as f:return json.load(f,object_pairs_hook=strict)
    return json.loads(path.read_bytes(),object_pairs_hook=strict)
def word_field(raw,i):
    end=i+2
    check(end<=len(raw),'length tag',i)
    length=int.from_bytes(raw[i:end],'little')
    check(end+length<=len(raw),'word truncated',length,i)
    return raw[end:end+length],end+length
def unpack(raw):
    pos=0
    def field():
        nonlocal pos
        data,pos=word_field(raw,pos)
        return int.from_bytes(data,'little')
    check(field()==23003,'version')
    n=field()
    check(n>0,'empty batch')
    for _ in range(n):
        head=tuple(field()for _ in range(5))
        body,pos=word_field(raw,pos)
        yield head,body
    check(pos==len(raw),'trailing bytes')
def header(src,name,meta):
    content=(src/'Bound23'/(name+'.lean')).read_text(encoding='utf-8-sig')
    a=meta['a'];u,v=meta['excluded'];s,t=meta['support']
    L,H=map(Fraction,(s,t));p,q=map(Fraction,(u,v))
    check(L<=p<=q<=H and L<H,name,'interval')
    raw=min(a*p,a*q)*U
    check(raw.denominator==1,name,'target shift')
    shift=int(raw)
    expected=f'⟨⟨"{name}",{s},{t}⟩,⟨"{name}",{u},{v}⟩,{a},{shift},panel⟩'
    check('def slab : Slab := '+expected in content,name,'slab')
    n=meta['nodes']
    check(f'def panel : Panel := ⟨{n},410,128,10^30,'in content,name,'shape')
    hosts=[]
    margins=[]
    records=re.findall(r'^def row(\d+) : Line := ⟨0x([0-9a-f]+),(\d+),(\d+)⟩$',content,re.M)
    check(len(records)==n,name,'line count')
    for i,(tag,digits,margin,peak)in enumerate(records):
        check(int(tag)==i,name,'line order')
        x=int(digits,16)
        check(x.bit_length()<=410*128,name,'trailing hosts')
        block=[((x>>(128*j))%(1<<128))-(1<<127)for j in range(410)]
        check(0<=int(peak)<410 and max(block)==block[int(peak)]==-int(margin)<0,
               name,i,'nonnegative or mislocated maximum')
        margins.append(int(margin))
        hosts.append([b+shift for b in block])
    quoted=json.dumps(hosts,separators=(',',':')).encode('ascii')
    check(digest(quoted)==meta['table_sha256'],name,'host table')
    check(min(margins)==meta['minimum_gap']and max(map(max,hosts))==meta['peak'],name,'gap')
    return p,q,sum(hosts,[]),margins
def check_term(item,head,body,prices,pad,totals):
    g,index,sign,n,d=head
    check(g<5 and sign in (0,1),'header',head)
    vs=item['v']
    check(item['kind']==members[g]and item['id']==index and item['den']==d and
          item['num']==((-1)**sign)*n,'mismatch',head,item['kind'],item['id'],item['num'],item['den'])
    check(0<n and 0<d<1<<292 and (1<<116)*d<1<<413 and (1<<248)*n*U<1<<413
          and centre*d+origin*n*U<1<<413,'width',head)
    check(len(body)<=52*pad and len(vs)==pad,'length',head,len(body),len(vs),pad)
    if g==4:
        audit=prices[index]
        check(audit['family']==item['family'] and audit['key']==item['key'] and
            audit['rate']==item['fee'] and sign==0,head,'price metadata')
    body=body.ljust(52*pad,b'\0')
    t=item['num']*U
    batch=[]
    upper=0
    exact=0
    for i,v in enumerate(vs):
        v0=int.from_bytes(body[i*52:i*52+31],'little')
        check(origin-v0==(-v if sign else v),head,'signed value',i)
        cash=int.from_bytes(body[i*52+31:i*52+52],'little')
        check(cash<1<<116,head,'reserved bits',i)
        # Exact signed division, independent of the packed-borrow argument.
        floor,rem=divmod(t*v,d)
        ceiling=floor+int(rem!=0)
        check(cash==ceiling+centre and (ceiling-1)*d<t*v<=ceiling*d,head,'round',i)
        exact+=int(rem==0)
        totals[i]+=ceiling
        batch.append(ceiling)
    return batch,exact
def audit(source,supp):
    manifest=actual(supp/'terms/summands.json')
    cards=actual(supp/'prices.json.gz')['programs']
    check(len(cards)==len(manifest['programs'])==6,'six intervals')
    result=[];prev=Fraction(23,125)
    for k,(letter,slab,meta,prices)in enumerate(zip('ABCDEF',slabs,manifest['programs'],cards,strict=True)):
        check(meta['program']==letter and meta['prices']==len(prices['prices']),'program order',k)
        l,u,expected,margins=header(source,slab,meta)
        check(l==prev and u>l,'gap or overlap',letter)
        prev=u
        binary=(source/'data/terms')
        ledger=(source/'Bound23'/('Ledger'+letter+'.lean')).read_text(encoding='utf-8-sig')
        batches=re.findall(r'^import Bound23\.Terms\.([A-F]\d+)$',ledger,re.M)
        check(batches==[p.stem for p in sorted(binary.glob(letter+'*.bin'))],letter,'files and imports')
        check(re.findall(r'\b([A-F]\d+)\.entries',ledger)==batches,letter,'entries order')
        itemfile=supp/'terms'/(letter+'.jsonl.gz')
        check(digest(itemfile.read_bytes())==meta['gzip_sha256'],letter,'compressed hash')
        count=collections.Counter();neg=collections.Counter();details=collections.Counter()
        ids=collections.defaultdict(list); fingerprints=hashlib.sha256()
        num=0;exact=0;canon=hashlib.sha256()
        size=410*meta['nodes'];totals=[0]*size
        with gzip.open(itemfile)as data:
            for tag in batches:
                check(tag==f'{letter}{num:04}',tag,num,'batch tag')
                raw=(binary/(tag+'.bin')).read_bytes()
                fingerprints.update(raw)
                lean=(source/'Bound23/Terms'/(tag+'.lean')).read_text(encoding='utf-8-sig')
                check(f'termsData% "data/terms/{tag}.bin"'in lean,tag,'Lean input')
                subtotal=[0]*size;nrows=0
                for head,body in unpack(raw):
                    line=next(data);canon.update(line)
                    item=json.loads(line,object_pairs_hook=strict)
                    charge,nonrounded=check_term(item,head,body,prices['prices'],size,totals)
                    subtotal=[a+b for a,b in zip(subtotal,charge,strict=True)]
                    nrows+=1;num+=1;exact+=nonrounded
                    g=item['kind']
                    count[g]+=1;ids[g].append(head[1])
                    if head[2]:neg[g]+=1
                    if g=='price':details[item['family']]+=1
                value=int(re.search(r'^def total : ℕ := 0x([0-9a-f]+)$',lean,re.M).group(1),16)
                block=b''.join((c+nrows*centre).to_bytes(52,'little')for c in subtotal)
                check(int.from_bytes(block,'little')==value,tag,'subtotal')
            check(not data.read(1),letter,'unused summands')
        check(num==meta['rows']<=16384 and totals==expected,letter,'ceiling sum')
        check(ids['price']==list(range(len(prices['prices']))),letter,'price ids')
        check(canon.hexdigest()==meta['lines_sha256'],letter,'plaintext hash')
        row=dict(program=letter,interval=[str(l),str(u)],support=meta['support'],slope=meta['a'],
                 groups=dict(count),negative_multipliers=dict(neg),families=dict(details),terms=num,
                 coordinates=num*size,exact=exact,shifted_margins=margins,scale=U,
                 binary_sha256=fingerprints.hexdigest(),table_sha256=meta['table_sha256'])
        result.append(row)
        print(letter,num,num*size,min(margins),flush=True)
    check(prev==Fraction(1,2),'last interval')
    ans=dict(programs=result,terms=sum(r['terms']for r in result),
        cells=sum(r['coordinates']for r in result),ceilings=sum(len(r['shifted_margins'])*410 for r in result))
    check(ans['terms']==13008 and ans['ceilings']==5740,'global totals')
    return ans
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--source',type=Path,required=True)
    args.add_argument('--supplement',type=Path,required=True)
    args.add_argument('--output',type=Path)
    opt=args.parse_args()
    result=audit(opt.source,opt.supplement)
    blob=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
    if opt.output:opt.output.write_bytes(blob)
    print(result['terms'],result['cells'],result['ceilings'],digest(blob))
