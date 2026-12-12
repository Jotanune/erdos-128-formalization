"""Independent exact tests for the three quota chambers.

Each matrix block is expanded into a sparse integer polynomial by first
taking inner products of columns. Nine exponents are encoded in base 256.
The script also reconstructs all 4-root prices by direct assignments to the
eight positions. No executable code or arithmetic from the producer is loaded.
"""
from pathlib import Path
import argparse,collections,hashlib,itertools,json,gzip,math,os,re
for z in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[z]='1'
def digest(b):return hashlib.sha256(b).hexdigest()
def fail_if(b,*detail):
    if b: raise ValueError(detail)
def unpack(b,n):
    fail_if(len(b)%n,'truncated data')
    return [int.from_bytes(b[i:i+n],'little')for i in range(0,len(b),n)]
def zig(d):
    return d//2 if not d%2 else -1-d//2
def load(a,b):
    f=unpack(a,24)
    west,n,E,H,d,r,L,R=f[:8]; D=2*H
    fail_if(west>1 or H<1 or n not in (4,5) or len(f)!=72+4*(d+r),'header')
    masks=f[8:72]
    fail_if(max(masks)>=d or L+R<=0,'profile index')
    profiles=[tuple(map(zig,f[i:i+4]))for i in range(72,72+4*d,4)]
    for p,u,a,q in profiles:
        fail_if(not(0<=a<=p<=D-u<=D and abs(q)<=D),'capacity')
    for i,c in enumerate(masks):
        p,_,a,_=profiles[c]
        for j,c1 in enumerate(masks):
            y,_,b1,_=profiles[c1]
            fail_if((a*b1>0 or (p-a)*(y-b1)>0)and not i&j&((1<<n)-1),'common root')
    terms=[]
    for i in range(72+4*d,len(f),4):
        u,v,l,h=f[i:i+4]
        fail_if(max(u,v)>67,'atom')
        terms.append((u,v,zig(l),zig(h)))
    z=int.from_bytes(b[:8],'little')*8+8
    fail_if(z>len(b)or(len(b)-z)%96,'matrix prefix')
    numbers=iter(unpack(b[8:z],8))
    groups=[]
    for _ in range(3):
        blocks=[]
        for _ in range(next(numbers)):
            code,dim,height=next(numbers),next(numbers),next(numbers)
            rows=[tuple(zig(next(numbers)) for _ in range(dim)) for _ in range(height)]
            blocks.append((code,dim,rows))
        groups.append(blocks)
    fail_if(next(numbers,None)!=None,'unaligned matrix')
    witnesses=[]
    for i in range(z,len(b),96):
        w,*coef=unpack(b[i:i+96],24)
        fail_if(w>=1<<36,'exponent')
        mon=sum(((w>>(4*j))&15)<<(8*j) for j in range(9))
        witnesses.append((mon,*map(zig,coef)))
    return (west,n,E,H,masks,profiles,L,R,terms),groups,witnesses

h,m,a,q,t,p,j,k,x=(1<<(8*i) for i in range(9))
base=(0,h,m,a,q); unit=1080000
def degree(v,i):return v//i&255
def monomial(c):return c%8 if c%8<5 else 0
def atom(u):
    if u<64:return base[monomial(u//8)]+base[monomial(u)]
    return (p,j,k,t)[u-64]
def priced(terms):
    out=collections.Counter()
    for u,v,L,R in terms:
        w=atom(u)+atom(v)
        out[w]+=L;out[w+t]+=R-L
    return out
def bounds(witnesses):
    out=collections.Counter(); bills=[collections.Counter()for _ in range(3)]
    for v,l,b,r in witnesses:
        plain=v%x; H=degree(v,h)%2; Q=degree(v,q)%2
        cap=plain-H*h-Q*q; factor=2-H
        bills[1][v]+=b
        if degree(v,x)==0:
            bills[0][v]+=l;bills[2][v]+=r
            B=max(l,b,r);A=min(l,b,r)
            if H or Q:
                out[v]+=2*(A+B)
                out[cap]+=(B-A)*factor
            else:
                out[v]+=4*B
        elif H or Q:out[cap]+=2*abs(b)*factor
        else:out[plain]+=4*max(0,b)
    return bills,out

def scale(a,f):return {v:a*n for v,n in f.items()}
def add(*args):
    out=collections.Counter()
    for f in args:out.update(f)
    return out
def mul(f,g):
    out=collections.Counter()
    for u,c in f.items():
        for v,d in g.items():out[u+v]+=c*d
    return out
def endpoint(e):
    return ({m:2,h:-2},{p:unit,j:2*unit,k:unit,0:-49680}) if e else (
            {h:-2},{p:unit,0:-49680})
def rate(west,i,c):
    if c==0:return {0:unit}
    if c==1:return {x:unit,x+x:-unit}
    if c<14:
        sign=({h:-1},({m:1,h:-1}if c>=8 else {h:1}),{h:1,m:-1})[i]
        mass=({0:2},{m:2},{a:2},{0:2,a:-4},{0:1,h:-2},{0:1,h:2,m:-2})[(c-2)%6]
        return scale(540000,mul(sign,mass))
    if c<21:
        return ({p:unit},{j:unit},{k:unit},{0:135000,h:-540000,h+h:540000,p:-unit},
            {m+m:540000,k:-unit},{m:540000,h+m:-unit,j:-unit},{t:unit,t+t:-unit})[c-14]
    if c<23:
        e=c==22
        lo,gap=(2617,333)if west else (2950,247)
        d,B=endpoint(e)
        coeff={0:99360}if i<=int(e) else {0:108*lo-99360,t:108*gap}
        return add(B,scale(-1,mul(d,add(coeff,scale(49680,d)))))
    if i!=1:return {}
    basic={p:unit,j+x:2*unit,0:-49680}
    if c==23:return add(basic,{x+x+k:unit})
    if west:return {}
    if c==24:return add(basic,{x+h+h:640000})
    return add(basic,{x+k:2*unit,k:-unit},mul({0:640000,x:-640000},{m+m:1,m+h:-2,h+h:1}))
def gram(cols,u,v):
    out=collections.Counter()
    for d,alpha in u:
        for e,beta in v:
            if hasattr(math,'sumprod'):s=math.sumprod(cols[d],cols[e])
            else:s=sum(z*zz for z,zz in zip(cols[d],cols[e]))
            out[alpha+beta]+=s
    return out
def assemble(west,i,blocks,meter):
    out=collections.Counter()
    for code,dim,rows in blocks:
        fail_if(code>=30,'block class',code)
        meter['factor_rows']+=len(rows)
        if not rows:continue
        cols=list(zip(*rows))
        if code<26:
            if code<2:
                core=base[:4]if dim in (17,29)else base
                basis=[a+b for a,b in itertools.combinations_with_replacement(core,2)]
                basis+=[a+t for a in core]+[p,j,k]
                if dim>23:basis.extend([v+x for v in basis if degree(v,m)==0])
            else:basis=base[:dim]
            fail_if(len(basis)!=dim,'basis',code,dim)
            colsmap=list(enumerate(basis))
            out.update(mul(rate(west,i,code),gram(cols,colsmap,colsmap)))
        else:
            e=code>=28
            fail_if(i>int(e)or dim%2 or dim>2*len(base),'paired shape',code,i,dim)
            split=dim//2
            u=list(enumerate(base[:split]));v=list(enumerate(base[:split],split))
            delta,B=endpoint(e);mark={h:2,a:2}if code%2 else {0:1,a:-2}
            out.update(mul(B,gram(cols,u,u)))
            out.update(mul(scale(-99360,delta),gram(cols,u,v)))
            out.update(mul(scale(49680,mul(delta,mark)),gram(cols,v,v)))
            meter['paired_blocks']+=1
    if i==1:
        reduced=collections.Counter()
        for v,c in out.items():reduced[v+min(degree(v,m),degree(v,x))*(h-m-x)]+=c
        return reduced
    return out
def same(f,g,*tag):
    for v in set(f)|set(g):fail_if(f[v]!=g[v],tag,hex(v),f[v],g[v])
def test_ticket(num,rec,f,bills,ws,meter):
    west,n,_,_,_,profiles,_,_,terms=f
    fail_if(n!=5-(num>=66)or west!=(66<=num<220),'zone or root',num)
    direct,envelope=bounds(ws)
    fail_if((len(profiles),len(terms),len(ws))!=(rec['features'],rec['terms'],rec['witness']),'sizes')
    for i,bl in enumerate(bills):same(assemble(west,i,bl,meter),direct[i],num,i)
    same(priced(terms),envelope,num,'envelope')
    meter.update({'chambers':3,'distinct_tickets':1,'witness_monomials':len(ws),'bilinear_terms':len(terms)})

def validate(src):
    d=src/'data/chambers'
    db=json.loads((d/'index.json').read_bytes())
    meter=collections.Counter()
    fail_if(len(db['records'])!=226 or len(db['members'])!=102,'census')
    H=hashlib.sha256();tickets={}
    for i,rec in enumerate(db['records']):
        a=(d/f't{i}.bin').read_bytes();b=(d/f'c{i}.bin').read_bytes()
        fail_if(i!=rec['id']or digest(a)!=rec['ticket']or digest(b)!=rec['evidence'],'digest',i)
        H.update(a);H.update(b)
        f,blocks,ws=load(a,b)
        test_ticket(i,rec,f,blocks,ws,meter)
        tickets[i]=f
    st=set()
    for member in db['members']:
        i=member['index']
        fail_if(member['sha256']!=db['records'][i]['sha256'],'fifth occurrence')
        st.add(i)
    fail_if(st!=set(range(66)),'fifths')
    meter.update({'five_root_uses':len(db['members']),'five_root_profiles':len(st)})
    return tickets,{'sha256_ticket_evidence_pairs':H.hexdigest(),'envelopes':dict(meter)}

def hosts(src):
    code=(src/'HostData/EightBase.lean').read_text(encoding='utf-8-sig')
    x=int(re.search(r'def book8 : Book := ⟨410,0x([0-9a-fA-F]+)',code).group(1),16)
    for k in range(410):
        g=[[(x>>(k*72+i*8+j))&1 for j in range(8)]for i in range(8)]
        fail_if(any(g[i][i]or any(g[i][j]!=g[j][i]or g[i][j]and any(a*b for a,b in zip(g[i],g[j]))for j in range(8))for i in range(8)),'invalid template',k)
        yield g

def tray(g,fields):
    # For every root order we split the four other positions into
    # two ordered pairs. Within each pair (and only there) reversal
    # leaves every feature invariant, hence the factor four.
    out={E:collections.Counter()for E in fields}
    for R in itertools.permutations(range(8),4):
        E=sum(g[u][v]<<(8*i+j)for i,u in enumerate(R) for j,v in enumerate(R))
        if E not in out:continue
        X=set(range(8))-set(R)
        masks={u:sum(g[u][w]<<i for i,w in enumerate(R))for u in X}
        for u,v in itertools.combinations(X,2):
            r,s=X-{u,v}
            out[E][(masks[u],masks[v],g[u][v],masks[r],masks[s],g[r][s])]+=4
    return out

def features(west,H,c1,c2,e):
    d=2*H; (p,u,a,q),(pp,uu,aa,qq)=c1,c2
    lo,gap=(2617,333) if west else (2950,247)
    z=(d,H-p,u,a,q,d,d,d);zz=(d,H-pp,uu,aa,qq,d,d,d)
    return [gap*(z[i]*zz[j]+z[j]*zz[i])for i in range(8)for j in range(8)]+[
       2*gap*e*p*pp,gap*e*(p*uu+u*pp),2*gap*e*u*uu,2*d*d*(10000*e-lo)]
def price(f):
    west,n,E,H,masks,profiles,L,R,terms=f
    val={};fs={}
    def vector(pair):
        if pair not in fs:
            i,j,e=pair
            fs[pair]=features(west,H,profiles[i],profiles[j],e)
        return fs[pair]
    def pair(i,j,e):
        a,b=masks[i],masks[j]
        return min(a,b),max(a,b),e
    def cell(a,b,c,d,e,g):
        u=pair(a,b,c);v=pair(d,e,g)
        if (u,v)not in val:
            p=vector(u);q=vector(v)
            X=Y=0
            for i,j,l,r in terms:
                y=p[i]*q[j]
                X+=l*y;Y+=r*y
            val[u,v]=(2*L*X,R*X+L*Y,2*R*Y)
        return val[u,v]
    def read(weights):
        vals=[0,0,0]
        for sig,mul in weights.items():
            for i,c in enumerate(cell(*sig)):vals[i]+=mul*c
        return vals
    return E,read
def bills(src,supp,tickets):
    M={};source=[]
    for name in 'BCD':
        with gzip.open(supp/'terms'/(name+'.jsonl.gz'))as z:
            for ordinal,t in enumerate(map(json.loads,z)):
                if t['kind']!='price':continue
                i=t['id']
                if name=='B'and not 2842<=i<2996:continue
                if name=='C'and i not in (22,23) and not(i<21 or 29<=i<35):continue
                if name=='D':
                    if not(i<1002 or 1199<=i<1441):continue
                    source.append(i)
                fail_if((name,i) in M or t['num']<=0 or t['den']<=0,'duplicate or rate',name,i)
                M[name,i]=ordinal,t['v']
    fail_if(source!=list(range(1002))+list(range(1199,1441)),'ordering')
    reference=(src/'Chambers/Native.lean').read_text(encoding='utf-8-sig')
    routes=[(int(u),int(v))for u,v in re.findall(r'\((\d+), (\d+)\)',reference.split('def references')[1].split('theorem')[0])]
    route_data=json.loads((src/'data/chambers/restriction.json').read_bytes())
    for i,(y,c),row in zip([*range(21),22,23],routes,route_data,strict=True):
        k=source[y]
        fail_if(row!={'new':i,'old':k,'index':y,'divisor':c} or c<1,'route',i)
        x=M['C',i][1];z=M['D',k][1]
        for b in range(410):
            fail_if(c*x[b]!=10130*z[b]or c*x[b+410]!=523*z[b]+9607*z[b+410],'restriction',i,b)
    scales=json.loads((src/'data/chambers/scales.json').read_bytes())
    fees=[]
    for name in 'BC':
        book=(src/f'Chambers/Fees{name}.lean').read_text(encoding='utf-8-sig')
        fees.extend(map(int,book.split('#[')[1].split(']')[0].split(',')))
    charged=[]
    for num,fee,record in zip(range(66,226),fees,scales,strict=True):
        name='B'if num<220 else 'C'
        i=num-66+2842 if name=='B'else num-220+29
        ordinal,v=M[name,i]
        fail_if((record['index'],record['program'],record['ordinal'],record['ident'],record['divisor'])!=(num,name,ordinal,i,fee)or fee<1,'price index',num)
        E,read=price(tickets[num])
        charged.append((E,read,name,i,v,fee))
    fields=sorted({E for E,*_ in charged})
    visits={e:0 for e in fields}
    active=0
    for b,g in enumerate(hosts(src)):
        C=tray(g,fields)
        for E in fields:visits[E]+=sum(C[E].values())
        for E,read,name,i,v,fee in charged:
            l,m,r=read(C[E])
            if name=='C':
                fail_if(2*m!=l+r,'nonaffine center',i,b)
                nodes=[12350*l,2743*l+9607*r]
            else:nodes=[l,m,r]
            for u,actual in enumerate(nodes):
                expected=fee*v[410*u+b]
                fail_if(expected!=actual,'charge',name,i,b,u,expected,actual)
                active+=(expected!=0)
    return {'affine_restrictions':len(routes),'restriction_cells':820*len(routes),
     'four_root_prices':len(charged),'template_positions':410*40320,
     'matching_positions_by_pattern':{str(k):v for k,v in visits.items()},
     'price_cells':410*(154*3+6*2),'nonzero_price_cells':active}
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',required=True,type=Path)
    parser.add_argument('--supplement',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    tickets,receipt=validate(args.source)
    receipt['prices']=bills(args.source,args.supplement,tickets)
    receipt['status']='PASS'
    raw=(json.dumps(receipt,sort_keys=True,indent=2)+'\n').encode()
    args.output.write_bytes(raw)
    print(raw.decode())
if __name__=='__main__':main()
