"""Rebuild all posted tariffs for the conditional squares and variable purchases.

Run with verify_projection_{laws,orbits,grams,prices}.py in the same folder.
Integer products use Python arbitrary precision. The purchases are evaluated
from the light-side identity, independent of the heavy-side implementation.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as Q
import gzip
from itertools import permutations,combinations,combinations_with_replacement
import json
from math import comb,factorial
from pathlib import Path
import re
import sys
import zipfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_projection_laws as iso
import verify_projection_prices as prices
from verify_projection_grams import signed,remap
from verify_projection_orbits import unsigned,atom
if not __debug__:raise RuntimeError('Assertions required')


def independent(g):
    return [x for x in range(1<<len(g))if all(not(x&t)for i,t in enumerate(g)if x>>i&1)]


def transpose7(src,raw):
    books=iso.certificate(src,7)
    out={}
    for i,(code,h)in enumerate(zip(raw(prices.larger+'roots10.json'),
                        prices.reindex7(src,raw),strict=True)):
        g=[0]*7
        for bit,(a,b)in enumerate(combinations(range(7),2)):
            if code>>bit&1:
                g[a]+=1<<b
                g[b]+=1<<a
        search=[]
        deg=[x.bit_count()for x in books[h]]
        for p in permutations(range(7)):
            if all(g[j].bit_count()==deg[t]for t,j in enumerate(p)) and iso.permuted(g,p)==books[h]:
                search.append(p)
        assert search
        out[i]=(h,independent(g),search)
    return out


class Atoms:
    def __init__(self,src,r):
        self.src=src
        self.d=d=src/'data/projection'
        self.r=r
        self.m=m=1 if r==8 else (9-r)//2
        self.keys=iso.certificate(src,r)
        self.width=1<<(r*m+comb(m,2))
        x={1:'A',3:'B',5:'C',7:'D',8:'E'}[r]
        self.x=x
        offsets=unsigned(d/f'dir{x}Start.bin','I')
        table=unsigned(d/f'dir{x}Rows.bin','B' if m==1 else 'H')
        self.images=[{}for _ in self.keys]
        for j,z in enumerate(iso.read(d/f'dir{x}Keys.bin',4)):
            h,v=divmod(z,8192)
            self.images[h][v]=table[offsets[j]:offsets[j+1]]
        orders=unsigned(d/f'party{r}start.bin','I')
        self.orders=[b-a for a,b in zip(orders,orders[1:])]
        self.atoms=[[] for _ in self.keys]
        for j,z in enumerate(iso.read(d/f'atom{x}base.bin',5)):
            h,l,u,e=atom(z)
            self.atoms[h].append((j,l,u,e))
        self.n=j+1
        self.checked=Counter()

    def compare(self,tag,outputs,handler):
        targets=[signed(self.d/'amount'/q/'cells.bin',self.n)for q in outputs]
        count=0
        for h,occurrences in enumerate(self.atoms):
            if not occurrences:continue
            rule=handler(h,self.images[h])
            if rule is None:
                for j,*_ in occurrences:
                    assert not any(t[j]for t in targets),(tag,j)
                continue
            scale,field=rule
            assert scale>0
            for j,l,u,e in occurrences:
                x,y=self.images[h][l],self.images[h][u]
                assert len(x)==len(y)==self.orders[h]
                if len(targets)==1:
                    a=sum(field(i,k,e)[0]for i,k in zip(x,y))
                    assert a*scale==targets[0][j],(tag,j,a*scale,targets[0][j])
                else:
                    a=b=c=0
                    for i,k in zip(x,y):
                        s,t,v=field(i,k,e)
                        a+=s
                        b+=t
                        c+=v
                    assert (a*scale,b*scale,c*scale)==tuple(t[j]for t in targets),(tag,j)
                count+=len(x)
        self.checked['active_transports']+=count
        self.checked['tables']+=len(outputs)
        self.checked['vertices']+=len(outputs)*self.n
        return count

    def scaled(self,h):
        t,k=divmod(factorial(self.r),self.orders[h])
        assert k==0
        return t*factorial(self.m)**2

    def table(self,name,blocks):
        d=self.d/name
        expected=[]
        count=0
        for n,rows in blocks:
            if rows:
                assert all(len(v)==n for v in rows)
                expected.extend(c for col in zip(*rows,strict=True)for c in col)
                count+=n*(n+1)//2
        assert expected==signed(d/'cols.bin',len(expected)),name
        packed=iter(signed(d/'matrix.bin',count))
        out=[]
        for n,vectors in blocks:
            if not vectors:out.append(None);continue
            a=[[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1):
                    a[i][j]=a[j][i]=next(packed)
            out.append(a)
        assert next(packed,None)is None
        return out

    def direct(self,tag,fields):
        d=self.d/'coeff'
        scale=list(iso.read(d/(tag+'scale.bin'),2))
        idx=unsigned(d/(tag+'places.bin'),'I')
        spec=[fields.get(i,([],[]))for i in range(len(self.keys))]
        mats=self.table('mat_'+tag,[(len(a),b)for a,b in spec])
        def handler(h,views):
            a,rows=spec[h]
            g=mats[h]
            if not rows:
                assert scale[h]==0
                return None
            positions={x:i for i,x in enumerate(a)}
            assert len(positions)==len(a)
            for x,i in positions.items():
                assert idx[h*self.width+x]==2048*h+i
            assert self.scaled(h)==scale[h]*factorial(self.m)**2
            def entry(x,y,e):
                return g[positions[x]][positions[y]],
            return self.scaled(h),entry
        return self.compare(tag,[tag],handler)

    def odd(self,raw):
        for family,key in zip(prices.families,prices.western,strict=True):
            if family=='lab'and self.r!=5:continue
            law=raw(prices.inverse+'law_'+key+'.json.gz')
            for j,groups in enumerate(law['grams']):
                data={b['h']:(b['codes'],b['factors'])for b in groups if b.get('k',5)==self.r}
                if data:self.direct(family+str(j)+self.x,data)

    def mixtures(self,raw,change):
        r=self.r
        d=self.d/'coeff'
        assert r in (5,7)
        chart=json.loads((self.d/'colour5.json').read_bytes())if r==5 else []
        signatures=[independent(g)for g in self.keys]
        if r==5:
            # Enumerate unordered wings under every automorphism.
            quintets=[]
            for h,g in enumerate(self.keys):
                auto=[p for p in permutations(range(5))if iso.permuted(g,p)==g]
                labels={}
                def pair(i,j,e):return max(i,j)*32+min(i,j)+1024*e
                for i,j in combinations_with_replacement(signatures[h],2):
                    for e in range(1 if i&j else 2):
                        v=pair(i,j,e)
                        labels[v]=min(pair(remap(p,i),remap(p,j),e)for p in auto)
                indices={z:i for i,z in enumerate(sorted(set(labels.values())))}
                quintets.append({z:indices[k]for z,k in labels.items()})
                assert list(indices)==[b+32*a+1024*e for e,a,b in chart[h]]
        for s,key in zip('abcde',prices.faces,strict=True):
            rec=raw(prices.larger+key+'.json.gz')
            name='mix'+str(r)+s
            scale=list(iso.read(d/(name+'scale.bin'),2))
            sizes=list(iso.read(d/(name+'sites.bin'),2))
            pos=unsigned(d/(name+'places.bin'),'I')
            p=[{}for _ in self.keys]
            left=[(0,[])]*len(self.keys)
            central=list(left)
            for u,source,a,b in rec['factors']:
                if u!=r:continue
                if r==7:
                    h,start,actions=change[source]
                    p[h]={x:pos[h*self.width+x]-2048*h for x in signatures[h]}
                    assert sorted(p[h].values())==list(range(len(start)))
                    assert any(all(p[h][remap(t,x)]==j for j,x in enumerate(start))for t in actions)
                else:
                    h=source;p[h]=quintets[h]
                    assert all(pos[h*self.width+x]==2048*h+i for x,i in p[h].items())
                n=sizes[h]
                assert len(set(p[h].values()))==n
                left[h]=2*n,a
                central[h]=n,b
            full=self.table('full_'+name,left)
            mid=self.table('mid_'+name,central)
            def handler(h,views):
                if not p[h]:
                    assert scale[h]==sizes[h]==0
                    return None
                assert self.scaled(h)==scale[h]*factorial(self.m)**2
                n=sizes[h]
                g,k=full[h],mid[h]
                def f(x,y,e):
                    i,j=p[h][x],p[h][y]
                    # Two times the quadratic at its endpoints, and
                    # the mixed coefficient from the two polarizations.
                    a,c=(2*g[i][j],2*g[i+n][j+n])if g else (0,0)
                    b=(g[i+n][j]+g[i][j+n]if g else 0)+(2*k[i][j]if k else 0)
                    return a,b,c
                return self.scaled(h),f
            self.compare(name,[name+str(j)for j in range(3)],handler)



    def market(self,raw,change,key,u,challenge=False):
        r=self.r
        d=self.d/'market'
        q='purchase'+str(r)+u
        fixed=r==8
        many=1 if fixed else 3
        assert r in (7,8)
        m=1<<r
        record=raw(prices.larger+key+'.json.gz')
        H=295000 if key=='J13f0'else 319700
        L=H if fixed else 295000
        def read(name,n):return list(iso.read(d/(q+name+'.bin'),n))
        counts=read('counts',4)
        scale=read('rates',2)
        groups=read('rules',26)
        bias=read('biases',2)
        codes=read('codes',1)
        lookup=read('index',1)
        chosen=defaultdict(list)
        for rate,entry in record['rules']:
            if 'quota'in entry:continue
            h=entry['t']if fixed else change[entry['t']][0]
            chosen[h].append((rate,entry))
        assert len(counts)==5*len(scale)==5*len(self.keys)
        assert len(lookup)==m*len(scale)
        assert len(groups)*m==len(bias)*5
        a=b=c=arms=0
        oracle={}
        F=2500000
        unit=500000000000000
        for h,g in enumerate(self.keys):
            if not chosen[h]:
                assert scale[h]==0
                continue
            assert scale[h]==self.scaled(h)
            sig=independent(g)
            n=len(sig)
            assert counts[5*h:5*h+5]==[a,a+len(chosen[h]),b,b+n,c]
            assert codes[b:b+n]==sig and all(lookup[m*h+x]==j for j,x in enumerate(sig))
            assert all(i in sig for v in self.images[h].values()for i in v)
            ledger=[0]*(n*(n+1)*many)
            for price,rule in chosen[h]:
                U,V,J,K,eta,gamma,root,weight,den,z=groups[a*10:a*10+10]
                first=bias[m*(a+a):m*(a+a+1)]
                last=bias[m*(a+a+1):m*(a+a+2)]
                assert max(first+last)<=10000 and root<r and eta<=10000 and z>0
                assert price>0 and weight==price*(1 if fixed else 10**24)
                assert [eta,gamma]==rule['ret'][::2] and z==rule['z']
                assert den==8*(250*z)*F*(unit*(10000 if fixed else 1000000))**2
                if fixed:
                    assert U==V==1 and root==rule['ret'][1] and first==last
                    assert [first[s]-5000 for s in sig]==rule['x']
                    tau=0
                else:
                    assert [U,V]==rule['u'] and min(U,V)>0
                    tau=rule['tau']
                    assert 0<=tau<=10000
                    h0,words,perms=change[rule['t']]
                    assert h==h0 and any(p[root]==rule['ret'][1] and all(
                        [bias_row[remap(p,x)]-5000 for x in words]==values
                        for bias_row,values in zip((first,last),rule['x'],strict=True))for p in perms)
                assert all(10000*J0*10**10==unit*(tick*10000*(bound-92000)*10**8
                      +(H-L)*max(U-V,0)*10000*(part**2))
                    for J0,tick,bound,part in ((J,U,L,tau),(K,V,H,10000-tau)))
                if challenge:
                    assert key=='J13f1'
                    assert J==K==unit*(H-92000)//100
                    J=K=unit*(314214-92000)//100
                lam=21*(10000-eta)
                zz=250*z
                def endpoint(tick,bids,floor):
                    T=10000*tick
                    columns=[]
                    for visit in sig:
                        part=tick*bids[visit]
                        U0=tick*10000*unit
                        p=part*unit
                        mass=part if visit>>root&1 else 0
                        y=2*p-U0
                        # Evaluate tangent at the actual retained part.
                        A=23*(2*(10000-eta)*10**8*T+eta*gamma*((20000-gamma)*T+2*gamma*mass))
                        q=(zz+147500-lam)*y-F*(A-floor)
                        columns.append((U0,p,y,floor,q))
                    return columns
                first=endpoint(U,first,J)
                last=first if fixed else endpoint(V,last,K)
                def cell(x,y):
                    a,b,d,j,t=x
                    u,v,k,s,l=y
                    # Polarize the opposite (light) branch.
                    base=t*l-4*zz*(115000*a*u+147500*d*k)-2*zz*F*(s*d+j*k)
                    edge=4*zz*F*b*v
                    return base,base+edge
                ceil=lambda n:-((-weight*n)//den)
                cursor=0
                for i in range(n):
                    for j in range(i+1):
                        l=cell(first[i],first[j])
                        if fixed:
                            ledger[cursor]+=ceil(2*l[0])
                            ledger[cursor+1]+=ceil(2*l[1])
                            cursor+=2
                            continue
                        g0=cell(last[i],first[j])
                        g1=cell(first[i],last[j])
                        t=cell(last[i],last[j])
                        for bit in (0,1):
                            ledger[cursor]+=ceil(2*l[bit])
                            ledger[cursor+1]+=ceil(g0[bit]+g1[bit])
                            ledger[cursor+2]+=ceil(2*t[bit])
                            cursor+=3
                assert cursor==len(ledger)
                a+=1
                arms+=1
            oracle[h]=ledger
            b+=n
            c+=n*(n+1)
        assert a*10==len(groups) and b==len(codes)
        if not challenge:
            assert [v for w in oracle.values()for v in w]==signed(d/(q+'values.bin'),c*many)
        def handler(h,X):
            if h not in oracle:return None
            row=oracle[h]
            def entry(x,y,e):
                i,j=lookup[m*h+x],lookup[m*h+y]
                if i<j:i,j=j,i
                t=many*(i*(i+1)+2*j+e)
                return row[t:t+many]
            return scale[h],entry
        if not challenge:
            self.compare(q,[q+str(i)for i in range(many)],handler)
            return dict(rules=arms,charged_cells=c*many)
        # Negative control. Only replace the density ceiling in the last
        # purchase, without altering the input certificate or optimizing.
        from verify_projection_orbits import decomposition
        value=[0]*self.n
        for h,occurrences in enumerate(self.atoms):
            if h not in oracle:continue
            k,f=handler(h,None)
            for j,l,a,e in occurrences:
                x,y=self.images[h][l],self.images[h][a]
                value[j]=k*sum(f(i,z,e)[0]for i,z in zip(x,y,strict=True))
        g4,g6=[signed(self.d/f'measured{r}/b.bin',12172)for r in(4,6)]
        g8,marginal=[signed(self.d/'priced8'/(p+'b.bin'),12172)for p in ('gram8','marginal')]
        negative=0
        for i,col in enumerate(decomposition(self.d,'E')):
            wrong=sum(map(value.__getitem__,col))
            if marginal[i]-1728*g4[i]-5760*g6[i]-g8[i]-wrong<0:negative+=1
        assert negative==4183,negative
        return dict(deliberately_wrong_short_endpoint_negative=negative)



    def tickets(self,raw):
        assert self.r==5
        from hashlib import sha256
        from math import gcd
        ch=self.src/'data/chambers'
        index=json.loads((ch/'index.json').read_bytes())['members']
        budgets=raw('CODEX_NATIVE_RESEARCH/density/S203N/internal.json')['budgets']
        group=[]
        for tag in prices.faces:
            for rate,rec in raw(prices.larger+tag+'.json.gz')['rules']:
                if 'quota' not in rec:continue
                digest=sha256(json.dumps(rec['quota'],separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
                group.append((tag,rate,rec['tag'],digest))
        assert group==[(r['block'],r['rate'],r['tag'],r['sha256'])for r in index]
        assert len(index)==102
        cache={}
        counts={}
        for code in 'bde':
            name='ticket'+code
            info=json.loads((self.d/'market'/(name+'.json')).read_bytes())
            text=(self.src/f'Projection/Recipes/{name}.lean').read_text('utf8')
            parsed=[(int(i),int(d),int(a),int(c)+1)for i,d,a,c in
                    re.findall(r'⟨⟨(\d+),by decide⟩,(\d+),(\d+),(\d+)⟩',text)]
            assert parsed==[tuple(x)for g in info for x in g]
            tag=prices.faces['abcde'.index(code)]
            assert sorted(q[0]for q in parsed)==[i for i,t in enumerate(index)if t['block']==tag]
            counts[code]=len(parsed)
            def handler(h,views):
                if not info[h]:return None
                requests=[]
                for j,word,u,v in info[h]:
                    offer=index[j]
                    s=offer['index']
                    if s not in cache:cache[s]=ticket(ch,s)
                    graph,n,labels,values=cache[s]
                    root=iso.parts(word>>16,5)
                    assert sorted(root)==list(range(5)) and iso.permuted(self.keys[h],root)==graph
                    signs=[labels[remap(root,q)]for q in range(32)]
                    v0=budgets[offer['sha256']]
                    units=4*v0['norm']*v0['gcd']
                    assert u>0 and v>0 and gcd(u,v)==1
                    assert u*units==v*offer['rate']*10**24*factorial(9)
                    assert all(x<n for x in signs)
                    slots=[signs[q%32]+n*(signs[q//32%32]+n*(q//1024))for q in range(2048)]
                    rounded=[[tuple(-((-z*u)//v)for z in line)for line in a]for a in values]
                    requests.append((slots,rounded))
                def field(x,y,e):
                    a=b=c=0
                    for ids,mat in requests:
                        l,m,h=mat[ids[x]][ids[y]]
                        a+=l
                        b+=m
                        c+=h
                    return a,b,c
                return 4,field
            self.compare(name,[name+str(i)for i in range(3)],handler)
        return counts


def ticket(ch,k):
    src=list(iso.read(ch/f't{k}.bin',24))
    assert src[:2]==[0,5]
    graph=iso.parts(src[2],5,8)
    d,n,N,lo,hi=src[3:8]
    idx=src[8:72]
    def integer(x):return x//2 if not x&1 else -(x+1)//2
    params=[tuple(map(integer,src[j:j+4]))for j in range(72,72+4*n,4)]
    raw=src[72+4*n:]
    assert len(raw)==4*N and n==4
    terms=[(x,y,integer(a),integer(b))for x,y,a,b in zip(raw[::4],raw[1::4],raw[2::4],raw[3::4])]
    features=[]
    for e in (0,1):
        for r,v,k,h in params:
            for p,u,j,s in params:
                l=(2*d,d-p,u,j,s)
                t=(2*d,d-r,v,k,h)
                q={8*i+y:247*(l[i]*t[y]+l[y]*t[i])for i in range(5)for y in range(5)}
                q.update({64:e*494*p*r,65:e*247*(p*v+u*r),66:e*494*u*v,
                           67:8*d*d*(10000*e-2950)})
                features.append(q)
    matrix=[]
    for f in features:
        row=[]
        for g in features:
            A=B=0
            for i,j,c,r in terms:
                x=f[i]*g[j]
                A+=c*x
                B+=r*x
            row.append((2*lo*A,hi*A+lo*B,2*hi*B))
        matrix.append(row)
    return graph,n,idx,matrix


def verify(src,raw,parts):
    changes=transpose7(src,raw)
    report={}
    for r in parts:
        a=Atoms(src,r)
        tests={}
        if r==8:
            for i,s in enumerate('ab'):
                rec=raw(prices.larger+'J13f'+str(i)+'.json.gz')
                a.direct('ten8'+s,{h:(independent(a.keys[h]),f)for h,f in rec['grams8']})
        else:a.odd(raw)
        if r in (5,7):a.mixtures(raw,changes)
        if r in (7,8):
            for i,key in enumerate(('J13f0','J13f1')if r==8 else prices.faces):
                tests[key]=a.market(raw,changes,key,'abcde'[i])
        if r==8:tests['challenge']=a.market(raw,changes,'J13f1','b',True)
        if r==5:tests['quota']=a.tickets(raw)
        report[r]=dict(totals=dict(a.checked),details=tests)
    if set(parts)=={1,3,5,7,8}:
        tables=sum(v['totals']['tables']for v in report.values())
        assert tables==len(list((src/'data/projection/amount').iterdir()))
    return report


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,required=True)
    a.add_argument('--archive',type=Path,required=True)
    a.add_argument('--parts',nargs='+',type=int,choices=[1,3,5,7,8],default=[1,3,5,7,8])
    opt=a.parse_args()
    with zipfile.ZipFile(opt.archive)as z:
        def raw(k):return prices.unpack(z.read(k))
        report=verify(opt.formal/'src',raw,opt.parts)
        print(json.dumps(report,indent=2,sort_keys=True))

