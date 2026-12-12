#!/usr/bin/env python3
"""Independent exact checks for Sparse halves at the one-third threshold.

Python 3.10+ and the three neighbouring JSON files suffice. There is no
solver, floating-point comparison or network call. All numbering starts at
zero except the 12 catalogue entries (1 through 12).
"""
from fractions import Fraction as Q
from itertools import combinations as choose, product
from pathlib import Path
from math import comb
import json

if not __debug__:
    raise RuntimeError("Run without -O so that every assertion is checked.")
folder = Path(__file__).resolve().parent
def read(name):
    return json.loads((folder / (name + ".json")).read_bytes())
D, T, B = Q(1,3), Q(1,50), Q(23,1152)
records = read('occurrence-tables')
models = {r['entry']:list(map(set,r['neighbours'])) for r in records['graphs']}
ch = models[11]
assert set(models) == set(range(1,13))
def from_edges(n,edges):
    rows = [set() for _ in range(n)]
    for x,y in edges:
        assert x != y and min(x,y) >= 0 and max(x,y) < n
        rows[x].add(y)
        rows[y].add(x)
    return rows

def induces(A,B,mapping):
    # All entries and all nonentries on the stated ordered list.
    return (len(mapping)==len(A) and len(set(mapping))==len(A)
            and all(0<=v<len(B) for v in mapping)
            and all((j in row)==(mapping[j] in B[mapping[i]])
                    for i,row in enumerate(A) for j in range(len(A))))

def isomorphism(A,B):
    assert len(A)==len(B)
    def signature(M):
        return [sorted(len(r&s) for s in M) for r in M]
    a,b=signature(A),signature(B)
    if sorted(a)!=sorted(b):return None
    def extend(f):
        if len(f)==len(A):
            result = [f[i] for i in range(len(A))]
            assert induces(A,B,result)
            return result
        live = set(range(len(B)))-set(f.values())
        candidates = []
        for i in range(len(A)):
            if i in f:continue
            ns = [j for j in live if a[i]==b[j] and
                  all((p in A[i])==(q in B[j]) and len(A[i]&A[p])==len(B[j]&B[q])
                      for p,q in f.items())]
            if not ns:return None
            candidates.append((len(ns),i,ns))
        _,i,ns = min(candidates)
        for j in ns:
            done = extend({**f,i:j})
            if done:return done
        return None
    return extend({})

def independent_sets(A,k):
    return [set(S) for S in choose(range(len(A)),k)
            if all(j not in A[i] for i,j in choose(S,2))]

def enumerate_rows(i,rows):
    # At row i, vertices of a fixed earlier incidence pattern may
    # be interchanged freely. Choose the initial segment of each type.
    if i==12:
        yield [{j for j in range(12) if (r>>j)&1} for r in rows]
        return
    r = 4-rows[i].bit_count()
    if r<0:return
    free = [j for j in range(i+1,12) if rows[j].bit_count()<4
            and not (rows[j]&rows[i])]
    for picks in choose(free,r):
        if any(j<k and rows[j]==rows[k] and j not in picks
               for k in picks for j in free):continue
        new = rows[:]
        for j in picks:
            new[i] |= 1<<j
            new[j] |= 1<<i
        yield from enumerate_rows(i+1,new)

def census():
    for A in models.values():
        for i,row in enumerate(A):
            assert len(row)==4 and i not in row
            assert all(i in A[j] and not row&A[j] for j in row)
    for A,C in choose(models.values(),2):
        assert isomorphism(A,C) is None
    count = {k:0 for k in models}
    for G in enumerate_rows(0,[0]*12):
        k = next(i for i,A in models.items() if isomorphism(G,A))
        count[k]+=1
    assert min(count.values())>0 and sum(count.values())==319
    print('Twelve-vertex enumeration:',count)

def shape_checks():
    for row in records['graphs']:
        A = models[row['entry']]
        P = independent_sets(A,4)
        assert P == list(map(set,row['independent_four_sets']))
        c = row['colours']
        if row['entry'] not in (1,2,11):
            assert len(c)==len(P) and set(c)<=set(range(3))
            assert all(c[i]!=c[j] or P[i]&P[j] for i,j in choose(range(len(P)),2))
    A = models[1]
    P = independent_sets(A,4)
    reps = [0,1,6,10,8,3]
    assert induces(from_edges(6,[(i,(i+1)%6) for i in range(6)]),A,reps)
    forced = 0
    for p in P:
        if any(j not in p and p!=A[j] and all(q & (p|A[j]) for q in P)
               for j in range(12)):
            forced+=1
        else:
            assert len(p&set(reps))==2
    assert forced==24
    print('Nine proper colourings and',forced,'impossible traces in the first entry.')

def second():
    data = read('second-patterns')
    A = models[2]
    P = independent_sets(A,4)
    assert list(map(set,data['occurrence_adjacencies']))==A
    assert list(map(set,data['chvatal_adjacencies']))==ch
    assert list(map(set,data['traces']))==P and len(P)==25
    K = [{j for j,q in enumerate(P) if not p&q} for p in P]
    root = [P.index(row) for row in A]
    assert root==[9,0,0,5,6,9,14,15,21,21,22,22]
    assert 7 not in A[3] and K[5]&K[15]=={20}
    excluded=set()
    for rec in data['exclusive_charts']:
        a,b = rec['edge_classes']
        for left,right in [(a,b),(b,a)]:
            assert any(r not in P[left] and root[r]!=left and
                       K[left]&K[root[r]]=={right} for r in range(12))
        excluded.update([a,b])
        assert all(20 not in K[k] for k in [a,b])
        edges = [(i,j) for i,v in enumerate(A) for j in v]
        edges += [(12+x,y) for x,k in enumerate([a,b,20]) for y in P[k]]
        G = from_edges(15,edges+[(12,13)])
        seq = [i+(12 if tag=='extra' else 0) for tag,i in rec['chart']]
        assert induces(ch,G,seq)
    remain=set(range(25))-excluded
    nine=[0,9,21,22,5,15,6,14,20]
    assert remain==set(nine)
    for a,b in [(5,15),(6,14)]:
        assert K[a]&K[b]&remain=={20}
        assert K[20]&K[a]&remain=={b} and K[20]&K[b]&remain=={a}
    edges = {(i,j) for i,j in choose(range(9),2) if nine[j] in K[nine[i]]}
    for lost,c in [((4,5),[0,1,0,1,2,2,0,2,1]),((6,7),[0,1,1,0,0,2,2,2,1])]:
        assert all(c[i]!=c[j] for i,j in edges-{lost})
    assert {tuple(row['choices']) for row in data['residual_charts']}==set(product(range(2),repeat=2))
    for row in data['residual_charts']:
        a,b=row['choices']
        extra=[(1,8),(2,8),(0,9),(3,9),(8,10),(8,11),(9,10),(9,11),
               (4+a,10),(5-a,11),(6+b,10),(7-b,11)]
        G=from_edges(12,[(i,j) for i,j in edges if j!=8]+extra)
        assert list(map(set,row['adjacencies']))==G
        assert induces(G,ch,row['map_to_chvatal'])
    print('Second entry: eight exclusive pairs, two colourings, four signature diagrams.')

def hexagon():
    A = from_edges(6,[(i,(i+1)%6) for i in range(6)])
    P = A+[set([i,i+3]) for i in range(3)]
    assert {tuple(sorted(t)) for t in P} == {tuple(sorted(t)) for t in independent_sets(A,2)}
    K = [{j for j,q in enumerate(P) if not p&q} for p in P]
    assert all(not K[i]&K[(i+1)%6] for i in range(6))
    assert K[0]&K[3]=={6}
    assert all(K[6]&K[i]=={j} for i,j in [(0,3),(3,0),(7,8),(8,7)])
    for a,b in product(range(2),repeat=2):
        tags = [2,1,5,4,0,3,7,8,0,3,6,6]
        edges = [(i,j) for i in (0,1,2,3,8,9) for j in range(12)
                 if tags[i] in P[tags[j]]]
        edges += [(4,5),(6,7),(4+a,10),(5-a,11),(6+b,10),(7-b,11)]
        G = from_edges(12,edges)
        assert isomorphism(G,ch)
        assert all(tags[j] in K[tags[i]] for i,j in edges)
    # Two active zones. In each, positions 1 and 4 are the two
    # halves of the hub and 2--3 is the active edge.
    edges=[]
    for s in (0,6):
        edges.extend((s+i,s+j) for i,j in choose(range(6),2) if (j-i)%3==1)
    tags=[3,6,0,3,6,0,4,7,1,4,7,1,2,5,8,8]
    for i,j in choose(range(16),2):
        if i//6==j//6 and i<12:continue
        a,b=tags[i],tags[j]
        if ((a<6 and b<6 and b in A[a]) or
            (a in (6,7) and b in (6,7)) or
            (b==8 and (a in (2,5) or a==j-8))):
            edges.append((i,j))
    G=from_edges(16,edges)
    assert any(
        isomorphism([{r for r,z in enumerate(S) if z in G[k]} for k in S],ch)
        for S in choose(range(16),12) if all(len(G[k]&set(S))==4 for k in S))
    print('Six-cycle signature witnesses and two-zone graph checked.')

def dot(u,v):
    assert len(u)==len(v)
    return sum((x*y for x,y in zip(u,v)),Q())
def rows(A,v):
    return [dot(row,v) for row in A]
def polar(A,u,v):
    return dot(u,rows(A,v))/2
def law(v):
    assert min(v)>=0 and sum(v)==1
def half(w,v):
    assert len(w)==len(v) and sum(v)==Q(1,2)
    assert all(0<=x<=cap for cap,x in zip(w,v))
def rational(values):
    return tuple(map(Q,values))

def eliminate(M,n):
    # A row [a_1,...,a_n,b] encodes a.x=b. All pivots are rational.
    m=[list(map(Q,v)) for v in M]
    step=0
    pivots=[]
    for j in range(n):
        k=next((k for k in range(step,len(m)) if m[k][j]),None)
        if k is None:continue
        m[k],m[step]=m[step],m[k]
        m[step]=[x/m[step][j] for x in m[step]]
        for k,r in enumerate(m):
            if k!=step and r[j]:
                m[k]=[x-r[j]*y for x,y in zip(r,m[step])]
        pivots.append(j)
        step+=1
    if any(r[-1] for r in m[step:]):return None
    free=[j for j in range(n) if j not in pivots]
    def lift(x):
        y=[Q()]*n
        for j,t in zip(free,x):y[j]=t
        for j,r in zip(pivots,m):
            y[j]=r[-1]-sum((r[a]*y[a] for a in free),Q())
        return tuple(y)
    return len(free),lift

def vertices(A,flat):
    n=len(A)
    eq=[[1]*n+[1]]+[A[j]+[D] for j in flat]
    ine=[[int(i==j) for i in range(n)]+[0] for j in range(n)]
    ine+=[A[j]+[D] for j in range(n) if j not in flat]
    d,lift=eliminate(eq,n)
    assert d<=4
    origin=lift([0]*d)
    basis=[lift([int(i==j) for i in range(d)]) for j in range(d)]
    linear=[]
    for r in ine:
        a,b=r[:-1],r[-1]
        q=dot(a,origin)
        linear.append([dot(a,x)-q for x in basis]+[b-q])
    found=set()
    for tight in choose(linear,d):
        sol=eliminate(tight,d)
        if sol is None or sol[0]:continue
        x=sol[1]([])
        if all(dot(c[:-1],x)>=c[-1] for c in linear):
            v=lift(x)
            law(v)
            assert min(rows(A,v))>=D
            found.add(v)
    assert found
    return found

def tree_tests(A,source,tree):
    assert len(source)==4
    if 'profiles' in tree:
        assert set(tree)=={'profiles'}
        v=list(map(rational,tree['profiles']))
        assert len(v)==4
        for w,f in zip(source,v):half(w,f)
        tests=[polar(A,v[i],v[j]) for i in range(4) for j in range(i,4)]
        assert max(tests)<=B
        return [max(tests)]
    assert set(tree)=={'edge','children'} and len(tree['children'])==2
    i,j=tree['edge']
    assert 0<=i<4 and 0<=j<4 and i!=j
    mid=tuple((a+b)/2 for a,b in zip(source[i],source[j]))
    out=[]
    for k,node in zip([i,j],tree['children']):
        child=list(source)
        child[k]=mid
        out+=tree_tests(A,child,node)
    return out

def symmetry(A,p):
    assert sorted(p)==list(range(len(A)))
    assert all(A[p[i]][p[j]]==a for i,r in enumerate(A) for j,a in enumerate(r))

def base(A,Vs,canonical):
    # Express the twelve coordinates in order of the original vertices.
    ix=[sorted(canonical).index(i) for i in canonical]
    A=[[A[i][j] for j in ix] for i in ix]
    Vs={tuple(v[i] for i in ix) for v in Vs}
    r=Q(1,6)
    def w(s,t):
        return s,r-s,s,r-t,t,r-s,t,r-t,r-t,r-s,s,t
    corners={(s,t) for s,t in product([0,r],repeat=2)}
    assert Vs=={w(s,t) for s,t in corners}
    swaps=[[5,2,1,3,11,0,6,8,7,10,9,4],[2,5,0,6,8,1,3,11,4,9,10,7],[4,7,11,9,0,8,10,1,5,3,6,2]]
    for k,p in enumerate(swaps):
        symmetry(A,p)
        for s,t in corners:
            assert tuple(w(s,t)[i] for i in p)==[w(r-s,t),w(s,r-t),w(t,s)][k]
    def f(s,t):
        return 0,r-s,t,r-t,t,0,0,0,r-t,0,s,0
    for s,t in [(0,0),(r/2,0),(r/2,r/2)]:half(w(s,t),f(s,t))
    for s,t in product([0,r/2,r],repeat=2):
        assert polar(A,f(s,t),f(s,t))==(s+t)*(r-t)

def line(k,A,Vs):
    indices={27:{0,1,2,4,5,10,12,14},54:{0,1,2,3,4,11,13,15}}[k]
    assert len(Vs)==2
    u,v=Vs
    assert u[2]!=v[2]
    for a in [0,Q(1,2),1]:
        w=tuple((1-a)*x+a*y for x,y in zip(u,v))
        f=tuple(x if i in indices else 0 for i,x in enumerate(w))
        half(w,f)
        assert polar(A,f,f)==Q(1,64)-(w[2]-Q(1,24))**2

def paired(A,Vs):
    def row(J):
        return tuple(Q(int(i in J),6) for i in range(16))
    corners=list(map(row,[(0,5,7,9,13,15),(2,4,7,9,13,15),(1,3,6,11,12,14),(1,3,8,10,12,14)]))
    assert set(corners)==Vs
    for pi,p in [
        ([0,1,3,2],[0,1,4,14,2,5,8,9,6,7,11,10,12,15,3,13]),
        ([1,0,2,3],[2,3,0,1,5,4,6,7,10,13,8,11,14,9,12,15]),
        ([2,3,0,1],[6,7,8,9,10,11,0,1,2,3,4,5,15,14,13,12])]:
        symmetry(A,p)
        assert all(corners[pi[k]][p[j]]==corners[k][j] for k in range(4) for j in range(16))
    first=list(map(row,[(0,1,5),(1,2,4),(3,12,14),(3,12,14)]))
    second=list(map(row,[(0,13,15),(2,13,15),(1,3,11),(1,3,8)]))
    for k in range(4):
        half(corners[k],second[k])
        assert all(0<=first[k][i]<=corners[k][i] for i in range(16) if i!=1)
        assert first[k][1]-corners[k][1]==(Q(1,6) if k<2 else -Q(1,6))
    # Polarisation at the standard basis vectors and their pairwise sums.
    for i in range(4):
        for j in range(i,4):
            q=[int(h==i)+int(h==j) for h in range(4)]
            p,r=q[0]+q[1],q[2]+q[3]
            for f,amount in [(first,r*(p+r)),(second,q[1]*p+2*p*r+q[3]*r)]:
                w=[dot(q,s) for s in zip(*f)]
                assert 36*polar(A,w,w)==amount
    assert (Q(1,2)+Q(7,24)-Q(7,24)**2)/36 < Q(17,864) < B

def supports():
    d=records['chvatal']
    extra,core=d['additional_indices'],d['neighbourhood_indices']
    P=independent_sets(ch,4)
    assert len(P)==20 and not independent_sets(ch,5)
    canonical=[P.index(n) for n in ch]
    assert sorted(canonical)==core and sorted(core+extra)==list(range(20))
    A=[[int(not p&q) for q in P] for p in P]
    assert all(sum(A[i][j] for i in core)==4 for j in range(20))
    assert len(d['supports'])==256
    feasible={}
    Vs={}
    tetra=read('half-tetrahedra')
    for mask,row in enumerate(d['supports']):
        assert mask==row['mask']
        S=row['support']
        assert S==sorted(core+[v for j,v in enumerate(extra) if (mask>>j)&1])
        H=[[A[i][j] for j in S] for i in S]
        if row['kind']=='strict_subregularizer':
            z=rational(row['lambda'])
            law(z)
            degrees=rows(H,z)
            assert max(degrees)<=D and min(degrees)<D
            assert row['positive_deficit_pattern_indices']==[i for i,h in zip(S,degrees) if h<D]
        else:
            assert row['kind']=='positive_primal'
            w=rational(row['weights'])
            law(w)
            assert min(w)>0 and min(rows(H,w))>=D
            feasible[mask]=S
    assert len(feasible)==23
    covered=[]
    for orbit in d['orbits']:
        k=orbit['representative']
        covered+=orbit['masks']
        for target in orbit['masks']:
            p=orbit['pattern_maps_from_representative'][str(target)]
            symmetry(A,p)
            assert {p[j] for j in feasible[k]}==set(feasible[target])
        S=feasible[k]
        H=[[A[i][j] for j in S] for i in S]
        flat=[S.index(i) for i in core]
        if k not in (9,13):
            regulator=rational(d['supports'][k]['positive_regularizer'])
            law(regulator)
            assert min(regulator)>0 and all(t==D for t in rows(H,regulator))
            flat=list(range(len(S)))
        V=vertices(H,flat)
        Vs[k]=V
        if k==0:base(H,V,canonical)
        elif k in (27,54):line(k,H,V)
        elif k==45:paired(H,V)
        elif k in (9,13):
            data=tetra[str(k)]
            assert data['sites']==S
            root=list(map(rational,data['root_capacities']))
            assert set(root)==V and len(V)==4
            costs=tree_tests(H,root,data['tree'])
            assert len(costs)=={9:41,13:73}[k]
            print('Support',k,':',len(costs),'terminal tetrahedra, maximum polar',max(costs))
    assert sorted(covered)==sorted(feasible)
    assert sorted(Vs)==[0,5,9,13,27,45,54]
    assert all(tuple(x[feasible[5].index(i)] if i in feasible[5] else Q() for i in feasible[45])
               in Vs[45] for x in Vs[5])
    print('All 256 supports. Orbit representatives and vertex counts:',
          {k:len(Vs[k]) for k in sorted(Vs)})

def small_vega():
    edges=[('r0','b0'),('r0','b1'),('r1','b1'),('b0','g0'),('g0','r1'),('x','y')]
    for j in 'rbg':
        for s in 'xy':
            edges.append((s,s+j))
            edges.extend((s+j,j+i) for i in ('0' if j=='g' else '01'))
        edges.extend(('x'+j,'y'+k) for k in 'rbg' if k!=j)
    G={frozenset(e) for e in edges}
    def check(cycles,drop=()):
        p={cycle[i-1]:a for cycle in cycles for i,a in enumerate(cycle)}
        A={uv for uv in G if not uv&set(drop)}
        assert {frozenset(p.get(i,i) for i in uv) for uv in A}==A
    check([['x','b1','y','r0'],['xg','r1','yg','b0'],['xr','xb','yb','yr']])
    check([['r0','b1'],['r1','b0'],['xr','xb'],['yr','yb']])
    check([['x','yg'],['xg','g0'],['yr','b0'],['yb','r1']],['y'])
    u=['xr','yb','xg','g0','r1']
    w=['b1','x','b0','yr','yg']
    myc=[(w[i],'xb') for i in range(5)]+[(u[i],u[i-1]) for i in range(5)]
    myc.extend((w[i],u[(i+d)%5]) for i in range(5) for d in (-1,1))
    assert {frozenset(e) for e in myc}=={uv for uv in G if not uv&{'r0','y'}}
    print('Index two: the three relabellings and the Mycielski representation.')

def polynomial():
    # 5000*t^2 times the difference in the large-block argument.
    p=[144,-1000,1400,Q(12500,9),Q(-5000,9)]
    for j in range(1,6):
        t=Q(j,5)
        q=Q(2,25)/t-t/9
        assert sum(a*t**i for i,a in enumerate(p))==5000*t*t*(Q(6,25)-q*(1+3*(1-t)/2-9*q/2))
    for u,v in [(5,6),(6,7)]:
        l=Q(u,25)
        a=[sum(p[j]*comb(j,i)*l**(j-i)*Q(v-u,25)**i for j in range(i,5)) for i in range(5)]
        b=[sum(a[j]*Q(comb(i,j),comb(4,j)) for j in range(i+1)) for i in range(5)]
        assert min(b)>0
        print('Bernstein',u,v,':',', '.join(map(str,b)))

if __name__=='__main__':
    census()
    shape_checks()
    second()
    hexagon()
    supports()
    small_vega()
    polynomial()
    print('Verified exact finite data. No graph-limit theorem is checked by this program.')
