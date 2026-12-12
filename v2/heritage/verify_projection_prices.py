"""Independent check of terminal prices from the exact primitive ledger.

The 129 terms comprise fixed nine-site inequalities, affine laws,
two larger families of nine- and ten-site policies and the reserve terms.
Use the archive, the public supplementary ledger and the data directory
of the formal sources, without executing any of their readers. Run next
to verify_projection_laws.py and verify_projection_grams.py.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
import argparse
from collections import Counter
import gzip
from fractions import Fraction as Q
import hashlib
from itertools import combinations
import json
from math import comb, gcd
from pathlib import Path
import re
import sys
import zipfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_projection_laws as iso
from verify_projection_grams import signed
if not __debug__:raise RuntimeError('Assertions required')


def digest(d):
    return hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()


def unpack(s):
    return json.loads(gzip.decompress(s)if s.startswith(b'\x1f\x8b')else s)


def pointer(d,p):
    assert p[0]=='/'
    for q in p.split('/')[1:]:
        q=q.replace('~1','/').replace('~0','~')
        d=d[int(q)]if isinstance(d,list)else d[q]
    return d


def classes():
    out={}
    for i in range(3232,3237):out['A',i]='fixed'
    for i in range(2999,3014):out['B',i]='fixed'
    for i in range(3014,3027):out['B',i]='affine'
    out['B',3079]='affine'
    for i in (3027,3028):out['B',i]='ten'
    for i in range(3029,3079):out['B',i]='reserve'
    for i in range(35,45):out['C',i]='reserve'
    for i in range(45,50):out['C',i]='nine'
    out['C',50]='ten'
    out['C',51]='affine'
    for key,lo in [('D',1765),('E',1441)]:
        for i in range(15):
            if i not in (6,7):out[key,i+lo]='fixed'if i<12 else 'affine'
    assert len(out)==129
    return out


def packed(src,k,include):
    nodes=3 if k in 'AB' else 2
    data={}
    for p in (src/'data/terms').glob(k+'*.bin'):
        d=p.read_bytes()
        j=0
        def piece():
            nonlocal j
            n=int.from_bytes(d[j:j+2],'little')
            x=d[j+2:j+2+n]
            j+=n+2
            assert len(x)==n
            return x
        def number():return int.from_bytes(piece(),'little')
        assert number()==23003
        for _ in range(number()):
            group,i,sign,u,v=(number()for j in range(5))
            w=piece()
            if group!=4 or (k,i)not in include:continue
            assert i not in data and sign==0 and 0<u and 0<v
            assert len(w)<=52*410*nodes
            w=w.ljust(52*410*nodes,b'\0')
            vals=[]
            for j0 in range(0,len(w),52):
                m=int.from_bytes(w[j0:j0+52],'little')
                primitive=(1<<247)-m%(1<<248)
                rounded=(m>>248)-(1<<114)
                assert rounded==-(-10**30*u*primitive//v)
                vals.append(primitive)
            data[i]=(u,v,vals)
        assert j==len(d)
    return data


def all_prices(src,supp,raw):
    ledger=unpack((supp/'prices.json.gz').read_bytes())['programs']
    include=classes()
    output={}
    for k,rec in zip('ABCDE',ledger[:5],strict=True):
        assert rec['index']['program']==k
        compressed=packed(src,k,include)
        dual=raw(rec['index']['source'])
        params=dual.get('params')or dual['regions'][0]['args']
        assert Q(params[0])==Q(23,1000)
        if k in 'BD':
            lo,hi=map(Q,dual['support'])
            assert Q(params[1])<=lo<=hi<=Q(params[2])
        else:lo,hi=map(Q,params[1:])
        assert (lo*10**6,hi*10**6)==bands[k]
        seen={}
        with gzip.open(supp/'terms'/(k+'.jsonl.gz'))as lines:
            for z in lines:
                item=json.loads(z)
                i=item['id']
                if item['kind']!='price' or (k,i)not in include:continue
                assert i in compressed
                assert (item['num'],item['den'],item['v'])==compressed.pop(i)
                d=rec['prices'][i]
                cost=pointer(dual,d['rate_pointer'])
                assert cost==d['rate']==item['fee'] and cost>0
                vals=item['v']
                assert gcd(*vals)==1 and max(map(abs,vals))>0
                assert Q(cost,10**14*max(map(abs,vals))).as_integer_ratio()==(item['num'],item['den'])
                assert digest(vals)==d['primitive_sha256']
                assert d['key']==item['key']
                seen[k,i]=(item['key'],vals)
        assert not compressed
        output.update(seen)
    assert set(output)==set(include)
    return output


bands={'A':(184000,295000),'B':(261700,295000),'C':(295000,314214),
       'D':(295000,315260),'E':(295000,319700)}
inverse='INVERSA_128_20261211/'
larger='FUSION_128_20261212/'
western=['lab1_west17a','union21_bundle22a','pin29_prova29','hinge23_bridge23_1']
families=['lab','flat','pin','hinge']
faces=['J11d1','J16b1','J16c1','J16d1','J17a1']


def five(d,raw,prices):
    # Check factors in the original order, and all directions of rounding.
    laws=[]
    for i,label in enumerate(('joint','rearranged')):
        law=raw(inverse+'ineq9_'+label+'.json')
        a=law['cost']
        n=10**(7+i)
        den=max(map(abs,a))
        g=gcd(*(-(-v*n//den)for v in a))
        laws.append((a,n,den*g,law['grams']))
    q=raw(inverse+'law_bond0_west17a.json')
    assert all(not x for v in q['b']for x in v)
    for a,h in zip(q['a'],q['grams'],strict=True):
        laws.append((a,q['scale'],q['den']**2,h))
    palette=json.loads((d/'colour5.json').read_bytes())
    for i,(a,n,w,g)in enumerate(laws):
        p=d/f'five_{i}'
        assert signed(p/'height.bin',410)==a
        vectors=[]
        for j,labels in enumerate(palette):
            rec=next(t for t in g if t['h']==j)
            assert rec['codes']==[b+32*a+1024*e for e,a,b in labels]
            vectors.extend(v for col in zip(*rec['factors'],strict=True)for v in col)
        assert vectors==signed(p/'cols.bin',len(vectors))
        desc=(d.parents[1]/f'Projection/Grids/row_five_{i}.lean').read_text('utf8')
        assert (', %d, %d⟩'%(n,w))in desc
    comparable=Counter()
    for (branch,i),kind in classes().items():
        if kind!='fixed':continue
        if branch in 'AB':
            s,t=divmod(i-(3231 if branch=='A'else 2999),3)
        else:
            y=i-(1765 if branch=='D'else 1441)
            s,t=divmod((4+y if y<6 else y-8),2)
        a,n,w,_=laws[s]
        for j,v in enumerate(prices[branch,i][1]):
            l,r=divmod(j,410)
            gap=w*v-(a[r]*n if l==t else 0)
            assert gap>=0
            comparable['upward'if gap else 'exact']+=1
    return dict(comparable)


def deck(d,key,count):
    size=(10*count+7)//8
    for z in iso.read(d/('deck'+key+'.bin'),size):
        row=iso.parts(z,count,10)
        if key in 'FD':
            assert all((u%512)<(107 if key=='F'else 410)for u in row)
        yield [(u%512,u//512)for u in row]


def project_affine(d,raw):
    R=list(deck(d,'R',8))
    D=list(deck(d,'D',9))
    F=list(deck(d,'F',72))
    lines=[]
    gains={}
    for family,key in zip(families,western,strict=True):
        data=raw(inverse+'law_'+key+'.json.gz')
        n=len(data['a'])-1
        assert n==len(data['b'])
        # Differentiate a degree n homogeneous polynomial. Its jth
        # coefficient sees the two adjacent lower-degree coefficients.
        for i,a in enumerate(data['a']):
            if family=='flat' and i==1:
                assert not any(a) and not any(data['b'][0]) and not data['grams'][i]
                continue
            tag=family+str(i)
            b=[0]*107
            for j,x in ((i-1,i),(i,n-i)):
                if x:
                    for m,v in enumerate(data['b'][j]):b[m]+=x*v
            assert signed(d/'line'/tag/'a.bin',410)==a
            assert signed(d/'line'/tag/'b.bin',107)==b
            lines.append([(8*t,sum(b[h]for h,e in r))for t,r in zip(a,R,strict=True)])
            sources='C'if family=='lab'else 'ABCD'
            amounts=[signed(d/'amount'/(tag+q)/'host.bin',1897)for q in sources]
            gaps=[]
            for h,(r,u)in enumerate(zip(D,F,strict=True)):
                val=40320*sum(a[i]for i,_ in r)+5040*sum(b[j]for j,e in u if e)
                gaps.append(val-sum(z[h]for z in amounts))
            gains[tag]=min(gaps)
            assert min(gaps)>=0
    assert len(lines)==9
    return lines,gains


def projections10(d,raw):
    out=[]
    margins={}
    for i,t in enumerate('ab'):
        rec=raw(larger+f'J13f{i}.json.gz')
        a,b=rec['marginal']
        assert signed(d/'line'/('ten'+t+'L.bin'),410)==a
        assert signed(d/'line'/('ten'+t+'H.bin'),410)==b
        out.append(list(zip(a,b,strict=True)))
        for r in (4,6):
            vectors=[]
            for j,factors in sorted(rec['grams'+str(r)]):
                vectors.extend(v for col in zip(*factors,strict=True)for v in col)
            assert vectors==signed(d/('ten%d_%d'%(r,i))/'cols.bin',len(vectors))
        g4,g6=[signed(d/f'measured{r}'/(t+'.bin'),12172)for r in(4,6)]
        g8,q,marginal=[signed(d/'priced8'/(p+t+'.bin'),12172)for p in ('gram8','buy','marginal')]
        minimum=None
        for j,view in enumerate(deck(d,'M',90)):
            supply=40320*sum(a[h]+e*b[h]for h,e in view)
            assert marginal[j]==supply
            gap=supply-1728*g4[j]-5760*g6[j]-g8[j]-q[j]
            assert gap>=0
            if minimum is None or gap<minimum:minimum=gap
        assert j==12171
        margins[t]=minimum
    return out,margins



def reindex7(src,raw):
    result=[]
    graphs=iso.certificate(src,7)
    for code in raw(larger+'roots10.json'):
        g=[0]*7
        for n,(i,j)in enumerate(combinations(range(7),2)):
            if code>>n&1:
                g[i]+=1<<j
                g[j]+=1<<i
        g=tuple(g)
        iso.verify_shape(g)
        options=[i for i,h in enumerate(graphs)if iso.shape_key(g)==iso.shape_key(h)and iso.iso(g,h)]
        assert len(options)==1
        result.append(options[0])
    assert sorted(result)==list(range(107))
    return result


def nonnegative(x,y,z):
    return min(x,z)>=0 and (y>=0 or y*y<=x*z)


def projections9(d,raw):
    shift=reindex7(d.parents[1],raw)
    D=list(deck(d,'D',9))
    F=list(deck(d,'F',72))
    lines=[]
    reports={}
    for key,u in zip(faces,'abcde',strict=True):
        data=raw(larger+key+'.json.gz')
        a,b=data['a']
        c,e=data['link']
        assert signed(d/'nine'/(u+'l.bin'),410)==a
        assert signed(d/'nine'/(u+'r.bin'),410)==b
        left,right=[signed(d/'nine'/(u+k+'.bin'),107)for k in 'ab']
        assert [left[i]for i in shift]==c and [right[i]for i in shift]==e
        lines.append([(3197*x-2950*z,10000*(z-x))for x,z in zip(a,b,strict=True)])
        def read(k):
            return [signed(d/'amount'/(k+u+str(j))/'host.bin',1897)for j in range(3)]
        squares=read('mix5'),read('mix7')
        charges=[read('purchase7')]
        if u in 'bde':charges.append(read('ticket'))
        actual=[]
        for i,(drop,two)in enumerate(zip(D,F,strict=True)):
            x=sum(a[j]for j,q in drop)
            y=sum(b[j]for j,q in drop)
            # Evaluate the quadratic stress at the two endpoints and the
            # midpoint, and recover the Bernstein coefficient by subtraction.
            def link(s,t):
                rho=2950*s+3197*t
                return sum((s*left[j]+t*right[j])*(rho-(s+t)*10000*edge)
                           for j,edge in two)
            A=2*link(1,0)
            C=2*link(0,1)
            B=link(1,1)-(A+C)//2
            g=[(40320*amount-sum(p[j][i]for p in squares))*10**24
               -2*sum(p[j][i]for p in charges)-10080*10**20*fee
               for j,(amount,fee)in enumerate(((2*x,A),(x+y,B),(2*y,C)))]
            assert nonnegative(*g),(key,i,g)
            actual.append(g)
        y=[(a,b,c)for a,b,c in actual if b<0]
        reports[u]=dict(hosts=len(actual),negative_middle=len(y),
            minimum_endpoint=min(min(a,c)for a,b,c in actual),
            minimum_discriminant_slack=min((a*c-b*b for a,b,c in y),default=None),
            total_rules=len(data['rules']),quadratics_sha256=digest(actual))
    return lines,reports


def coupon(s):
    t=re.fullmatch(r'⟨⟨(\d+),(\d+)⟩,(\d+),(\d+),\[(.+)\]⟩',s.strip())
    assert t
    lo,hi,p,q=map(int,t.groups()[:4])
    weights=[tuple(map(int,x))for x in re.findall(r'\((\d+),⟨(-?\d+),(-?\d+),(-?\d+)⟩\)',t[5])]
    assert ','.join('(%d,⟨%d,%d,%d⟩)'%w for w in weights)==t[5]
    assert p>0 and q>0 and all(nonnegative(x,y,z)for _,x,y,z in weights)
    return (lo,hi),p,q,weights


def coupons(src):
    # Parse numerical witnesses from the declarations. Independently
    # compare the resulting polynomial against every signed charge.
    text=(src/'Projection/Portfolio.lean').read_text('utf8').split('def voucher ')[1]
    result={}
    for t in text.splitlines():
        if '⟨⟨' not in t:continue
        if 'x.ident=' in t:
            k={'West':'B','UpperA':'D','UpperB':'E'}[t.split('"')[1]]
            i=int(t.split('x.ident=')[1].split()[0])
            desc=t.split('then ')[1].split(' else')[0]
        else:
            k,i='C',51
            desc=t
        result[k,i]=coupon(desc)
    assert len(result)==21
    nine=(src/'Projection/NineLine.lean').read_text('utf8').split('def fixedFee : Coupon := ')[1].splitlines()[0]
    for i in range(45,50):result['C',i]=coupon(nine)
    ten=(src/'Projection/TenLine.lean').read_text('utf8').split('def voucher10 ')[1]
    for key,t in zip([('B',3027),('B',3028),('C',50)],ten.splitlines()[1:4],strict=True):
        result[key]=coupon(t[t.index('⟨⟨'):])
    return result


def check_poly(cost,rule,row,bank):
    # The check works directly in homogeneous variables X=1-t, Y=t.
    # After elevating the terminal polynomial, the four coefficients
    # are integers. Bernstein binomial factors are retained on both sides.
    (lo,hi),p,q,weights=rule
    assert (lo,hi)==bands[cost]
    assert lo<hi
    n=len(row)//410-1
    assert n in (1,2)
    result=Counter()
    for i in range(410):
        target=[0]*4
        for j in range(n+1):
            v=2*q*row[410*j+i]*comb(n,j)
            for m in range(4-n):target[j+m]+=v*comb(3-n,m)
        for tag,x,y,z in weights:
            a,b=bank[tag][i]
            for m,rho in enumerate((lo,hi)):
                part=p*(10**6*a+rho*b)
                for j,u in enumerate((x,2*y,z)):
                    target[m+j]-=part*u
        assert min(target)>=0,(cost,i,target)
        for v in target:result['upward'if v else 'exact']+=1
    return result


def check(src,supp,raw):
    d=src/'data/projection'
    costs=all_prices(src,supp,raw)
    tables=five(d,raw,costs)
    aff,gains=project_affine(d,raw)
    higher,gaps=projections10(d,raw)
    middle,report=projections9(d,raw)
    checks=Counter()
    allrules=coupons(src)
    counts=Counter()
    for (branch,i),(label,v)in costs.items():
        kind=classes()[branch,i]
        counts[kind]+=len(v)
        if kind in ('fixed','reserve'):continue
        grant=allrules.pop((branch,i))
        bank=aff if kind=='affine'else [higher[int(branch=='C')]]if kind=='ten'else [middle[i-45]]
        checks.update(check_poly(branch,grant,v,bank))
    assert not allrules
    rows=Counter(classes().values())
    assert rows=={'fixed':40,'affine':21,'ten':3,'nine':5,'reserve':60}
    return dict(records=len(costs),monetary_entries=sum(counts.values()),groups=dict(rows),
                primitive_counts=dict(counts),fixed=tables,affine_minima=gains,
                nine_check=report,ten_minima=gaps,
                lifted_cubic_comparisons=dict(checks),
                row_hashes={k+str(i):digest(v)for(k,i),v in costs.items()},
                scope='Primitive, multiplier and directed ceiling checked for all 129 rows. The transfer for the 60 reserve rows is checked separately.')


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,required=True)
    a.add_argument('--supplement',type=Path,required=True)
    a.add_argument('--archive',type=Path,required=True)
    opt=a.parse_args()
    with zipfile.ZipFile(opt.archive)as z:
        def raw(k):return unpack(z.read(k))
        report=check(opt.formal/'src',opt.supplement,raw)
        print(json.dumps(report,indent=2,sort_keys=True))

