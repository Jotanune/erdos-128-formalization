"""Dissociation and squares on eight positions. Independent integer reader.
Use Python 3.11 or later with the standard library. No optimizer or search for a law.
Adjacency words use pairs in lexicographic order and the first pair is the low bit.
"""
from pathlib import Path
import math, json, hashlib, sys
from itertools import permutations, combinations, product, chain
from collections import defaultdict, Counter
from fractions import Fraction as Q
from functools import cache
from math import factorial as fac

def check(ok,why):
    if not ok: raise ArithmeticError(why)
def unique(items):
    d=dict(items)
    check(len(d)==len(items),'duplicate key')
    return d

@cache
def pairs(n):return tuple(combinations(range(n),2))
def unpack(n,k):
    b=[[0]*n for _ in range(n)]
    for j,(u,v) in enumerate(pairs(n)): b[u][v]=b[v][u]=(k>>j)&1
    return tuple(tuple(r) for r in b)
def pack(b,S):
    return sum(b[S[i]][S[j]]<<l for l,(i,j) in enumerate(pairs(len(S))))
def typ(b,roots=None):
    n=len(b)
    r=0 if roots is None else roots
    degree=[sum(row)for row in b]
    sigs=defaultdict(list)
    for i in range(r,n):
        if roots is None: key=(degree[i],tuple(sorted(degree[j] for j in range(n)if b[i][j])))
        else: key=(b[i][:r],degree[i])
        sigs[key].append(i)
    choices=[tuple(permutations(sigs[k])) for k in sorted(sigs)]
    return min(pack(b,tuple(range(r))+tuple(chain(*order)))for order in product(*choices))
def triangle(b):
    return any(b[i][j] and b[i][k] and b[k][j]for i,j,k in combinations(range(len(b)),3))
def catalogue():
    graphs=[((),)]
    for n in range(1,9):
        choices=set()
        for b in graphs[-1]:
            for inc in product(range(2),repeat=n-1):
                if max((sum(row)+u for row,u in zip(b,inc)),default=0)>sum(inc): continue
                if any(inc[i] and inc[j] and b[i][j]for i,j in pairs(n-1)):continue
                B=tuple(row+(u,)for row,u in zip(b,inc))+(inc+(0,),)
                choices.add(typ(B))
        graphs.append(tuple(unpack(n,t)for t in sorted(choices)))
    check(list(map(len,graphs))==[1,1,2,3,7,14,38,107,410],'catalogue')
    return graphs
def root_groups(G):
    # For every labelled type keep all maps to its canonical representative.
    dic=defaultdict(list)
    for i,b in enumerate(G):
        n=len(b)
        for w in permutations(range(n)):
            a=[0]*n
            for j,u in enumerate(w):a[u]=j
            dic[pack(b,w)].append((i,tuple(a)))
    for v in dic.values():
        check(len({i for i,_ in v})==1,'isomorphism collision')
    return dic
R=tuple(range(8))
def remaining(seq,part):return tuple(i for i in seq if i not in part)
def joint(groups,H,weights):
    for k in (2,3,4):
        C=Counter()
        for B,m in zip(H,weights):
            for S in combinations(R,k):
                T=remaining(R,S)
                i=groups[k][pack(B,S)][0][0]
                j=groups[8-k][pack(B,T)][0][0]
                C[i,j]+=m
        r,c=Counter(),Counter()
        for (i,j),m in C.items():r[i]+=m;c[j]+=m
        D=sum(weights)*math.comb(8,k)
        check(sum(C.values())==D,'mass')
        for i,j in product(r,c):check(D*C[i,j]==r[i]*c[j],('product',k,i,j))
        if k==2:check(1250*r[1]==343*D,'density')
        if k==3:check(500000000*r[2]==113237133*D,'path')
        print('Product',k,8-k,len(r),len(c))
def connected(b):
    seen={0}
    for _ in b:seen|={j for i in seen for j,x in enumerate(b[i])if x}
    return len(seen)==len(b)
def table(k,values):
    t={w:typ(unpack(5,w),k) for w in range(1024) if not triangle(unpack(5,w))}
    keys=sorted(set(t.values()))
    check(len(keys)==len(values),'flag number')
    ob=dict(zip(keys,values))
    return {i:ob[j]for i,j in t.items()}
def cyclic(H,Fval,Hval,weights,cost):
    F,A=table(3,Fval),table(2,Hval)
    check(len(F)==len(A)==388,'labelled flags of order five')
    invariant=set()
    center=set()
    for w in F:
        b=unpack(5,w)
        orbit={pack(b,P+Q0)for P,Q0 in product(permutations(range(3)),permutations((3,4)))}
        invariant.add(min(orbit))
        check(all(F[z]==F[w]for z in orbit),'symmetry')
        center.add(min(pack(b,(0,)+seq)for seq in permutations(range(1,5))))
        check(sum(A[pack(b,(0,j)+remaining(range(1,5),(j,)))]for j in range(1,5))==0,'centring')
    check((len(invariant),len(center))==(57,35),'dimensions')
    total=0
    for b,x,saved in zip(H,weights,cost):
        first=second=mixed=0
        for t in combinations(R,3):
            part=remaining(R,t)
            ft={p:F[pack(b,t+p)] for p in combinations(part,2)}
            for u,fu in ft.items():
                first+=fu*sum(ft[v]for v in combinations(remaining(part,u),2))
        for t in permutations(R,2):
            part=remaining(R,t)
            at={p:A[pack(b,t+p)] for p in combinations(part,3)}
            for u,hu in at.items():
                v=remaining(part,u)
                second+=hu*at[v]
                mixed+=hu*sum(F[pack(b,t+(j,)+remaining(v,(j,)))]for j in v)
        score=2*first+9*second-6*mixed
        check(score==saved,'eight-position entry')
        total+=x*score
    # The normalized expectation is total / (3360 * sum(weights)).
    check(total<0,'cyclic sign')
    rel=Q(-total,max(map(abs,cost))*sum(weights))
    check(Q(22,10**8)<rel<Q(23,10**8),'normalized margin')
    print('Opposite of relative price',rel)

def annihilators(k,labels):
    def contrast(e):return 1250*e-343
    if k==2:
        for t in sorted({s for P,_ in labels for s in P}):
            yield [sum(contrast((m>>ell)&1) for ell,(i,j) in enumerate(pairs(3))
                       if P[3-i-j]==t)for P,m in labels]
        yield [500000000*(m.bit_count()==2)-113237133 for _,m in labels]
    if k==4:yield [contrast(m)for _,m in labels]
def complement(M,rows):
    exclude=[]
    basis=[]
    for z in rows:
        check(all(sum(u*v for u,v in zip(z,r))==0 for r in M),'kernel')
        for q,j in zip(basis,exclude):
            z=[a*q[j]-b*z[j]for a,b in zip(z,q)]
        check(any(z),'forced kernel independence')
        exclude.append(next(i for i,t in enumerate(z)if t))
        basis.append(z)
    return [i for i in range(len(M))if i not in exclude]
def schur(M,keep,D):
    # Downward comparison in the order of symmetric quadratic forms.
    n=len(keep)
    B=[[(M[i][j]<<192)//D-(i==j)*(n+(1<<132))for j in keep]for i in keep]
    while B:
        p=B[0][0]
        check(p>0,('nonpositive pivot',p,len(B)))
        v=B[0][1:]
        n-=1
        B=[[s-t*w//p for s,t in zip(row[1:],v)]for row,w in zip(B[1:],v)]
        for i in range(n):B[i][i]-=n
def flag(B,roots,part):
    codes={t:sum(B[t][u]<<i for i,u in enumerate(roots)) for t in part}
    return min((tuple(codes[t]for t in perm),pack(B,perm)) for perm in permutations(part))
def squares(k,groups,H,weights,D):
    m=(8-k)//2
    agg=defaultdict(Counter)
    count=0
    for b,x in zip(H,weights):
        for S in combinations(R,k):
            T=remaining(R,S)
            for tag,order in groups[k][pack(b,S)]:
                roots=tuple(S[i] for i in order)
                flags={p:flag(b,roots,p)for p in combinations(T,m)}
                A=agg[tag]
                for p,l in flags.items():A[l,flags[remaining(T,p)]]+=x
    for tag,c in sorted(agg.items()):
        alphabet=sorted({l for l,r in c})
        M=[[c[l,r]*fac(m)**2 for r in alphabet]for l in alphabet]
        check(all(len(z)==len(M) and min(z)>0 for z in M),'strict support')
        check(M==list(map(list,zip(*M))),'symmetry')
        mult=sum(v[0][0]==tag for v in groups[k].values())
        count+=mult*sum(map(sum,M))
        if k==0:
            s=list(map(sum,M))
            check(all(a*b==D*M[i][j] for i,a in enumerate(s)for j,b in enumerate(s)),'rank one')
            keep=[0]
        else:
            keep=complement(M,annihilators(k,alphabet))
        schur(M,keep,D)
        yield len(M),len(keep)
    check(count==D,('multiplicity',k))
def main(path):
    raw=Path(path).read_bytes()
    print('SHA256',hashlib.sha256(raw).hexdigest())
    vals=json.loads(raw,object_pairs_hook=unique)
    check(set(vals)=={'x','F','H','cost'},'input keys')
    weights=vals['x']
    for k,n in [('x',410),('F',218),('H',91),('cost',410)]:
        check(len(vals[k])==n and all(type(y) is int for y in vals[k]),k)
    check(math.gcd(*weights)==1 and (min(weights)<<60)>sum(weights),'primitive interior point')
    C=catalogue()
    N=tuple(sum(map(connected,C[n]))for n in range(2,9))
    check(N==(1,1,3,6,19,59,267),'connected types')
    print('Connected parameters',N,flush=True)
    H=C[8]
    groups={k:root_groups(C[k]) for k in (0,2,3,4,5,6)}
    joint(groups,H,weights)
    cyclic(H,vals['F'],vals['H'],weights,vals['cost'])
    print('All 410 signed components agree',flush=True)
    blocks=[]
    for k in (0,2,4,6):
        part=list(squares(k,groups,H,weights,40320*sum(weights)))
        blocks+=part
        print('Root number',k,'orders and ranks',part,flush=True)
    check(len(blocks)==48 and sum(n for n,r in blocks)==1690 and
          sum(r for n,r in blocks)==1668,'Gram totals')
    print('Verified the eight-position obstruction, including the 48 positive blocks.')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('eight.json'))
