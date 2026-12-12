"""Independent finite reader for the strict low-density theorem.

Python 3.11+, standard library only. Run without -O. Place check_forms.py
and density7751.json.gz in the same directory. The programs read data but
neither invoke other tools nor fetch any material.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'

import sys,json,gzip,hashlib
from functools import cache
from fractions import Fraction as Q
from math import comb,lcm,factorial
from collections import defaultdict, Counter
from itertools import permutations, combinations, product
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from check_forms import R,b,h,profile,tariffs,adverse,valid

if not __debug__:raise SystemExit('Run with assertions enabled.')
N=410


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def unique(items):
    data=dict(items)
    assert len(items)==len(data)
    return data


def rational(s):
    assert type(s)in (str,int)
    return Q(s)


def ints(L,n):
    assert type(L)is list and len(L)==n and all(type(z)is int for z in L)


def decode(name):
    blob=(here/name).read_bytes()
    plain=gzip.decompress(blob)if name.endswith('.gz')else blob
    return json.loads(plain,object_pairs_hook=unique),sha(blob)


@cache
def pairs(n):
    return tuple(combinations(range(n),2))


def code(A,indices):
    out=0
    for bit,(i,j)in enumerate(pairs(len(indices))):
        out |= A[indices[i]][indices[j]]<<bit
    return out


def graph(n,w):
    a=[[0]*n for _ in range(n)]
    for bit,(i,j)in enumerate(pairs(n)):
        a[i][j]=a[j][i]=(w>>bit)&1
    return tuple(tuple(r)for r in a)


def representatives(A,r):
    # r < 0 is an unpointed host. Otherwise freeze each of 0,...,r-1.
    deg=tuple(map(sum,A))
    first=max(0,r)
    cells=defaultdict(list)
    for i in range(first,len(A)):
        if r<0:
            label=(deg[i],tuple(sorted(d for d,x in zip(deg,A[i])if x)))
        else:
            label=(A[i][:r],deg[i])
        cells[label].append(i)
    for order in product(*(permutations(cells[key])for key in sorted(cells))):
        yield tuple(range(first))+sum(order,())


@cache
def independent(A):
    return tuple(x for x in range(1<<len(A))
                 if all(not A[i][j] or not x>>i&x>>j&1 for i,j in pairs(len(A))))


def adjoin(A):
    # Every independent neighbourhood is tried. There is no degree cutoff.
    for x in independent(A):
        row=tuple(x>>i&1 for i in range(len(A)))
        yield tuple(v+(s,) for v,s in zip(A,row))+(row+(0,),)


def catalogue():
    graphs=[((),)]
    for n in range(1,9):
        numbers=set()
        for g in graphs[-1]:
            for f in adjoin(g):
                words=(code(f,idx)for idx in representatives(f,-1))
                numbers.add(min(words))
        graphs.append(tuple(graph(n,v) for v in sorted(numbers)))
    assert list(map(len,graphs))==[1,1,2,3,7,14,38,107,410]
    return graphs


def first_guard(cat):
    # Select an unordered pair when the six unused positions span no edge.
    out=[]
    for A in cat[8]:
        t=0
        for i,j in pairs(8):
            others=[x for x in range(8)if x!=i and x!=j]
            if not any(A[p][q]for p,q in combinations(others,2)):
                t+=25*A[i][j]-4
        out.append(t)
    assert out[0]==-112 and max(map(abs,out))==147
    return out


def check_repair(doc,guard):
    assert doc['fac']['weights'][0]==760510742
    prior=25510742
    delta=760510742-prior
    scale,remainder=divmod(delta*10**4,147)
    assert scale==5*10**10 and remainder==0
    old=[c-scale*z for z,c in zip(guard,doc['agg'],strict=True)]
    assert old[0]==4981761850967 and max(old[1:])<0
    return dict(first=guard[0],uniform_norm=147,old_first=old[0],
                new_first=doc['agg'][0],difference_unit=scale)


def extension_code(A,R,L):
    # Every free vertex carries its complete ordered incidence to R.
    return tuple(sum(A[z][x]<<i for i,x in enumerate(R))for z in L)+(code(A,L),)


def basis(root,k):
    r=len(root)
    graphs=[root]
    for _ in range(k):
        graphs=[t for g in graphs for t in adjoin(g)]
    cols={extension_code(g,range(r),range(r,r+k)):
          min(code(g,p)for p in representatives(g,r)) for g in graphs}
    names={z:i for i,z in enumerate(sorted(set(cols.values())))}
    assert len(cols)==len(graphs)
    return {key:names[z] for key,z in cols.items()}


def dot_matrix(f,n):
    assert len(f)==n
    for row in f:ints(row,n)
    columns=list(zip(*f,strict=True))
    return [[sum(a*b for a,b in zip(u,v)) for v in columns]for u in columns]


def tables(cat,doc,r):
    k=(8-r)//2
    roots=cat[r]
    start=sum(len(cat[t])for t in range(0,r,2))
    factors=doc['fac']['factors'][start:start+len(roots)]
    sums=[[0]*N for _ in roots]
    views=[defaultdict(list)for _ in roots]
    index={code(g,range(r)):j for j,g in enumerate(roots)}
    multis=[sum(code(g,x)==code(g,range(r))for x in permutations(range(r))) for g in roots]
    flags=[basis(g,k)for g in roots]
    dims=[len(set(t.values()))for t in flags]
    masks=[{x:j for j,x in enumerate(independent(g))} for g in roots]
    grams=[dot_matrix(f,n)for f,n in zip(factors,dims,strict=True)]
    # Enumerate ordered root injections directly. Only the exact ordered
    # template is charged, with no canonical relabelling of these roots.
    plans=[]
    for R0 in permutations(range(8),r):
        free=tuple(x for x in range(8)if x not in R0)
        plans.append((R0,free))
    count=0
    hits=0
    costs=factorial(k)**2
    for host,A in enumerate(cat[8]):
        events=[Counter()for _ in roots]
        mass=0
        for R0,free in plans:
            j=index.get(code(A,R0))
            if j is None:continue
            hits+=1
            matrix=grams[j]
            colours=flags[j]
            sig=masks[j]
            orbit=factorial(r)//multis[j]
            for L in combinations(free,k):
                T=tuple(x for x in free if x not in L)
                # The two choices of orientation are included separately.
                u=extension_code(A,R0,L)
                t=extension_code(A,R0,T)
                i=colours[u]
                z=colours[t]
                sums[j][host]+=costs*matrix[i][z]
                count+=1
                mass+=costs*orbit
                if r==6:
                    event=(A[L[0]][T[0]],*sorted([sig[u[0]],sig[t[0]]]))
                elif r==4:
                    event=(u[-1],*sorted([sig[u[0]],sig[u[1]]]),
                              *sorted([sig[t[0]],sig[t[1]]]))
                else:continue
                events[j][event]+=costs
        assert mass==factorial(8)
        for j,charges in enumerate(events):
            for e,cnt in charges.items():views[j][e].append((host,cnt))
    shape_counts=dict(roots=r,dimensions=dims,templates=len(roots),matches=hits,
                      ordered_splits=count,extension_pairs=sum(map(len,views)),
                      entries=sum(t*t for t in dims),products=sum(t**3 for t in dims))
    return sums,views,masks,shape_counts


def reorder(points,index):
    # The six-root purchase parameters use a second fixed template order.
    return [points[index.index(i)]for i in range(len(points))]


def guards(six,cat,index,direct):
    covered=[0]*N
    hits=[0]*N
    for j,table in enumerate(six):
        root=cat[6][index.index(j)]
        aut=sum(code(root,p)==code(root,range(6))for p in permutations(range(6)))
        total=[0]*N
        edges=[0]*N
        for (e,i,k),data in table.items():
            for host,n in data:
                total[host]+=n
                edges[host]+=e*n
        for u in range(N):
            # Two orders of the deleted pair, and all labelled root maps.
            assert total[u]%(2*aut)==edges[u]%(2*aut)==0
            total[u]//=2*aut
            edges[u]//=2*aut
            covered[u]+=total[u]
            hits[u]+=edges[u]
        low=[25*z-4*v for z,v in zip(edges,total)]
        high=[7751*v-40000*z for z,v in zip(edges,total)]
        if j==0:assert low==direct
        yield low
        yield high
    assert covered==[28]*N
    assert hits==[sum(map(sum,g))//2 for g in cat[8]]


def descriptor(row,mask):
    assert type(row)is list and len(row)in(7,8,11)
    t,x,g,A,T,L,G,*extra=row
    assert type(t)is int and 0<=t<len(mask)
    assert type(g)is int and g>0
    size=len(mask[t])
    ints(x,size)
    assert all(abs(z)<=g for z in x)
    price=tuple(map(rational,(A,T,L,G)))
    assert abs(price[2])<=h
    if len(extra)==1:
        ints(extra[0],size)
        assert any(extra[0])
    elif len(extra)==4:
        q,p,u,r=extra
        for part in (q,p,u):ints(part,size)
        assert any(q) or any(p)
        assert 0<=rational(r)<=1
        assert all(abs(xi)+abs(ui)<=g for xi,ui in zip(x,u))
    return price


def coefficients(row,price,table):
    # All three columns here are in units of 1/(4*D*g^2).
    t,x,g=row[:3]
    D=lcm(*(q.denominator for q in price))
    A,T,L,G=(int(q*D)for q in price)
    variable=len(row)==11
    if variable:
        q,p,u,r=row[7:]
        z=rational(r)
        a,d=z.numerator,z.denominator
    elif len(row)==8:q=row[7]

    @cache
    def column(e,i,j):
        w=x[i]*x[j]
        lead=2*g*(L*e-T)
        B=e*D*g*g-4*G*g*g+lead*(x[i]+x[j])+(e*D+4*A)*w
        if not variable:return B,0,0
        C=lead*(u[i]+u[j])+(e*D+4*A)*(u[i]*x[j]+x[i]*u[j])
        H=e*D*max(0,u[i]*u[j])+4*max(0,A)*u[i]*u[j]
        return B,C,H

    @cache
    def localisation(i,j):
        if not variable:return q[i]*q[j],0,0
        z=q[i]*q[j]
        y=p[i]*p[j]
        return (d*d*(z+y),d*d*(q[i]*p[j]+p[i]*q[j]),
                4*(a*a*z+(d-a)**2*y))

    for (e,i,j,*tail),counts in table.items():
        w,c,f=column(e,i,j)
        if tail and len(row)>7:
            m,n,z=localisation(*tail)
            value=m*w+n*c+z*f
        else:value=w
        yield value,counts


def purchase(row,price,table):
    v=[0]*N
    for charge,counts in coefficients(row,price,table):
        for host,n in counts:v[host]+=n*charge
    return v


def negative_tests(rows,masks):
    t=next(r for r in rows if len(r)==11)
    u=next(r for r in rows if len(r)==8)
    s=next(r for r in rows if len(r)==7)
    invalid=[(-1,u),(0,t),(0,s)]
    attempted=0
    for key,r in invalid:
        for index0,z in [(0,key-1),(1,r[1][:-1]),(2,0),(5,'51/100')]:
            changes=r[:]
            changes[index0]=z
            try:descriptor(changes,masks[6 if len(r)==7 else 4])
            except AssertionError:attempted+=1
            else:raise ArithmeticError('Invalid decision')
    faults=[t[:-1]+['1001/1000'],t[:-1]+['-1/1000'],
            t[:-2]+[[t[2]+1]+t[-2][1:],t[-1]],
            t[:7]+[[0]*len(t[1])]*2+t[-2:],
            u[:-1]+[[0]*len(u[1])],u[:-1]+[u[-1][1:]]]
    for r in faults:
        try:descriptor(r,masks[4])
        except AssertionError:attempted+=1
        else:raise ArithmeticError('Malformed localisation')
    return attempted


def reduction(doc,cat,direct):
    assert set(doc)=={'l','R','b','policies','fac','agg','six_template_order'}
    assert tuple(map(rational,(doc['l'],doc['R'],doc['b'])))==(8*b,R,b)
    address=doc['six_template_order']
    assert sorted(address)==list(range(38))
    assert set(doc['fac'])=={'factors','weights'} and len(doc['fac']['factors'])==48
    gram=[]
    events={}
    masks={}
    shape=[]
    for k in (0,2,4,6):
        g,e,m,tests=tables(cat,doc,k)
        gram.extend(g)
        if k==6:e,m=(reorder(a,address)for a in (e,m))
        events[k],masks[k]=e,m
        shape.append(tests)
    rows=doc['policies']
    assert len(rows)==2289
    weights=doc['fac']['weights']
    ints(weights,len(rows)+76)
    assert min(weights)>0
    prices=[descriptor(t,masks[6 if len(t)==7 else 4])for t in rows]
    offers=tariffs(prices)
    assert offers['prices']==334
    rejected=negative_tests(rows,masks)
    gross={18:[0]*N,30:[0]*N}
    signed=hashlib.sha256()
    shapeTotals=Counter()
    rounded=Counter()
    count=0

    def add(num,vec,den=None):
        nonlocal count
        count+=1
        ints(vec,N)
        if den is None:
            size=max(map(abs,vec))
            assert size>0
            den=10**14*size
        assert type(den)is int and den>0 and num>0
        signed.update(str([num,den,vec]).encode('ascii')+b'\n')
        for d,values in gross.items():
            scale=10**d*num
            exact=0
            for host,cost in enumerate(vec):
                whole=scale*cost
                charge=-((-whole)//den)
                assert whole<=den*charge<whole+den
                exact+=(whole==den*charge)
                values[host]+=charge
            rounded[str(d)+'_exact']+=exact
            rounded[str(d)+'_upward']+=N-exact

    for j,v in enumerate(guards(events[6],cat,address,direct)):
        add(weights[j],v)
    variable_weight=0
    for w,row,price in zip(weights[76:],rows,prices,strict=True):
        size=len(row)
        shapeTotals[{7:'six',8:'four',11:'variable'}[size]]+=1
        if size==11:variable_weight+=w
        hist=events[6 if size==7 else 4][row[0]]
        add(w,purchase(row,price,hist))
    for value in gram:add(1,value,factorial(8)*10**20)
    assert count==2413
    assert shapeTotals=={'six':717,'four':1153,'variable':419}
    assert variable_weight==3076843160079125
    ints(doc['agg'],N)
    assert gross[18]==doc['agg']
    assert all(max(v)<0 for v in gross.values())
    info={str(d):{'maximum':max(v),'hosts':[i for i,t in enumerate(v)if t==max(v)],
                  'totals':v} for d,v in gross.items()}
    return (dict(layout=shape,charges=dict(shapeTotals),guards=76,grams=len(gram),
        policy_weight=variable_weight,tariffs=offers,rejected_descriptors=rejected,
        comparisons=dict(rounded),rows_sha256=signed.hexdigest(),results=info),
        events[4],masks[4])


def separation(views,masks):
    """Distinguish a fixed localizer and a variable offer on one test law.

    The test law is a rational vector on hosts. It need not occur as the
    sampled law of a graph. No such assumption enters either theorem.
    """
    example,digest=decode('separation.json')
    assert set(example)=={'row','weights','b','R'}
    weights=example['weights']
    ints(weights,N)
    assert min(weights)>=0 and sum(weights)>0
    row=example['row']
    assert len(row)==11 and row[0]==0
    price=descriptor(row,masks)
    upper=rational(example['R'])
    assert b==rational(example['b']) and upper==Q(969,5000)
    valid(price,upper)
    q,p,v,r=row[7:]
    n=len(p)
    assert n==16
    cells=views[0]
    base=row[:7]
    fixed=[[Q(0)]*n for _ in range(n)]
    norm=0
    for (event,counts),(value,visits)in zip(cells.items(),
                                           coefficients(base,price,cells),strict=True):
        assert counts==visits
        i,j=event[-2:]
        total=sum(weights[u]*num for u,num in counts)
        # Each entry contributes twice to the symmetric quadratic form.
        fixed[i][j]+=total*value
        fixed[j][i]+=total*value
        norm+=total*(q[i]*q[j]+p[i]*p[j])
    assert norm>0
    # Eliminate from the last coordinate. The recursive Schur complement
    # is positive definite exactly when all these pivots are positive.
    pivots=[]
    for j in reversed(range(n)):
        pivot=fixed[j][j]
        assert isinstance(pivot,Q) and pivot>0
        pivots.append(str(pivot))
        for i in range(j):
            t=fixed[i][j]/pivot
            for k in range(j):fixed[i][k]-=t*fixed[j][k]
    values=purchase(row,price,cells)
    mass=sum(q0*t for q0,t in zip(weights,values,strict=True))
    D=lcm(*(q.denominator for q in price))
    quotient=Q(mass,4*D*row[2]**2*rational(r).denominator**2*norm)
    assert quotient<-Q(26,10**6)
    return dict(sha256=digest,ratio=str(quotient),count=len(pivots),
                reverse_pivots_sha256=sha(('\n'.join(pivots)+'\n').encode('ascii')))


def main():
    doc,sig=decode('density7751.json.gz')
    cat=catalogue()
    guard=first_guard(cat)
    repaired=check_repair(doc,guard)
    polynomial=profile()
    false=adverse()
    record,views,masks=reduction(doc,cat,guard)
    receipt=dict(source_sha256=sig,profiles=polynomial,
                 adverse_prices=false,original_rejection=repaired,
                 separation=separation(views,masks),**record)
    print(json.dumps(receipt,sort_keys=True,ensure_ascii=True,indent=2))


if __name__=='__main__':main()

