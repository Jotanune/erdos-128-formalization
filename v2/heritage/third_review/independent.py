#!/usr/bin/env python3
"""Second reading of the finite tables for the one-third paper.

Usage: python -B independent.py PATH_TO_ANC. Only standard Python is needed.
All assertions are exact. The checks concern the finite argument, not the
limit or structural theorems cited in the paper.
"""
from pathlib import Path
from itertools import combinations as pairs, product, permutations
from collections import Counter
from fractions import Fraction as Q
from math import gcd, comb, factorial
from functools import reduce
from hashlib import sha256
import sys, json
if not __debug__:
    raise RuntimeError("Enable assertions")
anc=Path(sys.argv[1])
def unique(pairs):
    x=dict(pairs)
    assert len(x)==len(pairs)
    return x
def read(p):return json.loads((anc/p).read_bytes(),object_pairs_hook=unique)
A=read("occurrence-tables.json")
B=read("second-patterns.json")
C=read("half-tetrahedra.json")
graphs={r["entry"]:tuple(map(frozenset,r["neighbours"])) for r in A["graphs"]}
report={"sha256":{p.name:sha256(p.read_bytes()).hexdigest()for p in anc.glob("*.json")}}
assert len(graphs)==len(A["graphs"])==12
ch=graphs[11]
def sets(g,b):return tuple(frozenset(x)for x in pairs(range(len(g)),b)if not any(j in g[i] for i,j in pairs(x,2)))
def iso(A,B):
    # Early signatures prune only. An explicit bijection must match every entry.
    n=len(A)
    if n!=len(B):return None
    def colour(G,i):return tuple(sorted(len(G[i]&g)for g in G))
    sets_a=[colour(A,i)for i in range(n)]
    sets_b=[colour(B,i)for i in range(n)]
    cand=[{j for j in range(n)if c==sets_b[j]}for c in sets_a]
    live=set(range(n))
    if not all(cand):return None
    stack={}
    def rec():
        if len(stack)==n:
            x=[stack[k]for k in range(n)]
            assert set(x)==set(range(n))
            assert all(B[x[i]]=={x[j]for j in A[i]}for i in range(n))
            return x
        idx=min((i for i in range(n)if i not in stack),key=lambda i:(-len(A[i]&stack.keys()),len(cand[i])))
        for v in cand[idx]&live:
            if all((t in A[idx])==(a in B[v])for t,a in stack.items()):
                stack[idx]=v; live.remove(v)
                done=rec()
                if done:return done
                live.add(v);del stack[idx]
    return rec()
def model(n,edges):
    q=[set()for _ in range(n)]
    for a,b in edges:
        assert 0<=a<n and 0<=b<n and a!=b
        q[a].add(b);q[b].add(a)
    return tuple(map(frozenset,q))
def generate():
    # Relabel 0 and its four independent neighbours first. Each of the
    # last seven sites is a subset of those four. Sort the mask list
    # and keep the least image under the 24 permutations of the four.
    relab=[[sum(1<<p[i]for i in range(4)if m>>i&1)for m in range(16)]for p in permutations(range(4))]
    def adjstart(word,remaining):
        if len(word)==7:
            if sum(remaining)==0 and all(tuple(sorted(t[m]for m in word))>=word for t in relab):
                yield word
            return
        for m in range(word[-1]if word else 0,16):
            rem=tuple(x-((m>>i)&1)for i,x in enumerate(remaining))
            if min(rem)>=0 and max(rem)<=6-len(word):yield from adjstart(word+(m,),rem)
    for code in adjstart((),(3,3,3,3)):
        edges=[(0,j+1)for j in range(4)]
        edges += [(j+1,k+5)for j in range(4)for k,m in enumerate(code)if m>>j&1]
        # The remaining seven vertices are now labelled. No isomorphism
        # pruning is used during this second part of the enumeration.
        def extend(i,missed,nbh):
            if i==7:
                assert sum(missed)==0
                yield model(12,edges)
                return
            pool=[h for h in range(i+1,7)if missed[h] and not (code[i]&code[h]) and not (nbh[h]&nbh[i])]
            for v in pairs(pool,missed[i]):
                rem=missed[:]; rem[i]=0; nxt=nbh[:]
                for h in v:
                    rem[h]-=1;nxt[h]|=1<<i
                    edges.append((i+5,h+5))
                yield from extend(i+1,rem,nxt)
                for _ in v:edges.pop()
        yield from extend(0,[4-m.bit_count()for m in code],[0]*7)
def census():
    for g in graphs.values():
        assert len(g)==12
        for i,N in enumerate(g):
            assert len(N)==4 and i not in N and all(i in g[j]and not (N&g[j])for j in N)
    assert not any(iso(a,b) for a,b in pairs(graphs.values(),2))
    hits=Counter()
    for g in generate():
        v=next(i for i,G in graphs.items()if iso(g,G))
        hits[v]+=1
    assert set(hits)==set(graphs)
    report["alternative_census"]=dict(sorted(hits.items()))
    # Check that the selected Chvatal graph has chromatic number > 3
    # by excluding a cover by three disjoint independent four-sets.
    S=sets(ch,4)
    assert len(S)==20 and not sets(ch,5)
    assert all(len(a|b|c)<12 for a,b,c in pairs(S,3))
    tests=0
    for rec in A['graphs']:
        idx=rec['entry'];g=graphs[idx]; P=sets(g,4)
        assert P==tuple(map(frozenset,rec['independent_four_sets']))
        if idx in (1,2,11):continue
        colours=rec['colours']
        assert len(colours)==len(P) and set(colours)<=set(range(3))
        for i,j in pairs(range(len(P)),2):
            assert P[i]&P[j] or colours[i]!=colours[j]
            tests+=1
    report['proper_intersection_tests']=tests

def reductions():
    P=sets(graphs[1],4)
    survive=[p for p in P if all(i in p or r==p or any(not s&(p|r)for s in P) for i,r in enumerate(graphs[1]))]
    cyc=[0,1,6,10,8,3]
    assert len(survive)==9 and all(len(p & set(cyc))==2 for p in survive)
    assert all((cyc[j]in graphs[1][cyc[i]])==((i-j)%6 in (1,5))for i,j in pairs(range(6),2))
    G=graphs[2];P=sets(G,4)
    labels=[P.index(q)for q in G]
    assert labels==[9,0,0,5,6,9,14,15,21,21,22,22]
    def possible(i,j,stack):return {k for k in stack if not (P[k]&(P[i]|P[j]))}
    assert 7 not in G[3] and possible(5,15,range(25))=={20}
    todo={(1,11),(2,10),(3,13),(4,12),(7,24),(8,23),(16,19),(17,18)}
    assert todo=={tuple(r["edge_classes"])for r in B["exclusive_charts"]}
    for r in B['exclusive_charts']:
        a,b=r['edge_classes']
        for i,j in ((a,b),(b,a)):
            assert any(n not in P[i] and q!=i and possible(i,q,range(25))=={j}for n,q in enumerate(labels))
            assert P[i]&P[20] and not P[i]&P[j]
        chart=[p+12*(t=="extra") for t,p in r['chart']]
        assert len(set(chart))==12
        tags=[a,b,20]
        for i,j in pairs(range(12),2):
            x,y=sorted((chart[i],chart[j]))
            value=y in G[x] if y<12 else x in P[tags[y-12]] if x<12 else (x,y)==(12,13)
            assert value==(j in ch[i])
    S=[0,9,21,22,5,15,6,14,20]
    assert set(S)==set(range(25))-set.union(*(set(z)for z in todo))
    for a,b in ((5,15),(6,14)):
        ai,bi=labels.index(a),labels.index(b)
        assert ai not in P[b] and bi not in P[a] and ai in P[20] and bi in P[20]
        assert possible(a,b,S)=={20} and possible(a,20,S)=={b} and possible(b,20,S)=={a}
    for i,c in [((5,15),"010122021"),((6,14),"011002221")]:
        assert all(P[a]&P[b] or (a,b)==i or c[S.index(a)]!=c[S.index(b)]for a,b in pairs(S,2))
    # Derive all forced pairs directly from the position names and trace sets.
    # An anchor is a genuine root, the last two extra positions have label 20.
    anchors=[labels.index(s)for s in S[:4]]+[None]*4+[3,7,None,None]
    tags=S[:8]+[5,15,20,20]
    for a,b in product(range(2),repeat=2):
        edges=[]
        for i,j in pairs(range(12),2):
            if anchors[i] is not None:value=anchors[i]in P[tags[j]]
            elif anchors[j] is not None:value=anchors[j]in P[tags[i]]
            elif j<8:
                value=(i,j)in ((4,5),(6,7))
                assert (not P[tags[i]]&P[tags[j]])==value
            elif i<8:value=(i in (4+a,6+b))==(j==10)
            else:value=False
            if value:edges.append((i,j))
        assert iso(model(12,edges),ch)
    # Six-cycle traces. Reconstruct the stated twelve vertices for
    # two active indices, without using a search for a suitable subset.
    roots=[frozenset(((i-1)%6,(i+1)%6))for i in range(6)]
    Qs=roots+[frozenset((i,i+3))for i in range(3)]
    def allowed(i,j):return {h for h,p in enumerate(Qs)if not p&(Qs[i]|Qs[j])}
    for i in range(3):
        assert not allowed(i,i+1) and allowed(i,i+3)=={i+6}
        assert allowed(i,6+i)=={i+3} and allowed(i+3,6+i)=={i}
    for a,b in product(range(2),repeat=2):
        tags=list(range(6))+[0,3,7,8,6,6]
        edges=[(i,j)for i,j in pairs(range(12),2)if i<6 and i in Qs[tags[j]]]
        edges.extend([(6,7),(8,9),(6+a,10),(7-a,11),(8+b,10),(9-b,11)])
        assert iso(model(12,edges),ch)
    tags=[6,0,3,6,7,1,4,7,2,5,8,8]
    cert=[7,1,5,11,4,0,2,8,3,6,10,9]
    for i,j in pairs(range(12),2):
        x,y=tags[i],tags[j]
        if i//4==j//4 and i<8:edge=j==i+1
        elif x<6 and y<6:edge=y in roots[x]
        elif y==8:edge=(x in (2,5) or x==j-4)
        else:edge=x in(6,7) and y in(6,7)
        assert edge==(cert[j]in ch[cert[i]]),(i,j)
    report['reductions']=dict(first_excluded=24,second_exclusive=8,
        residual_cases=4,hexagonal_cases=4,printed_two_zone_map=True)

def clip(n,rows):
    """Intersect the simplex by successive half-spaces. Homogeneous integer rays.

    Two old vertices form an edge if their common tight constraints isolate
    exactly these two vertices. Intersect only such pairs with the clipping plane.
    """
    poly={tuple(int(k==i)for k in range(n)):(1<<n)-1-(1<<i) for i in range(n)}
    for j,row in enumerate(rows):
        vals={x:sum(v*t for v,t in zip(x,row,strict=True))for x in poly}
        plus=[x for x,v in vals.items()if v>0]
        minus=[x for x,v in vals.items()if v<0]
        bit=1<<(n+j)
        out={x:(b if vals[x] else b|bit)for x,b in poly.items()if vals[x]>=0}
        for u,v in product(plus,minus):
            common=poly[u]&poly[v]
            if any((active&common)==common and x not in (u,v) for x,active in poly.items()):continue
            w=[vals[u]*b-vals[v]*a for a,b in zip(u,v)]
            g=gcd(*w)
            assert g>0 and min(w)>=0
            z=tuple(x//g for x in w)
            assert z not in out
            out[z]=common|bit
        poly=out
    return {tuple(Q(t,sum(p))for t in p)for p in poly}
def polar(v,w,G):
    return sum(v[i]*w[j] for i,row in enumerate(G)for j in row)/2
def probabilities(v):return tuple(map(Q,v))
def vertices():
    P=sets(ch,4)
    canonical=[P.index(r)for r in ch]
    core=sorted(canonical)
    extra=sorted(set(range(20))-set(core))
    graphs=[{j for j,q in enumerate(P)if not p&q}for p in P]
    assert all(len(neigh&set(core))==4 for neigh in graphs)
    weights=A['chvatal']
    assert extra==weights['additional_indices'] and core==weights['neighbourhood_indices']
    def selection(k):return sorted(core+[v for j,v in enumerate(extra)if (k>>j)&1])
    def restricted(S):return [{j for j,v in enumerate(S) if v in graphs[u]}for u in S]
    passed={}
    assert len(weights['supports'])==256
    for k,item in enumerate(weights['supports']):
        assert item['mask']==k and selection(k)==item['support']
        G=restricted(selection(k))
        accept='weights'in item
        w=probabilities(item['weights'if accept else'lambda'])
        assert min(w)>=0 and sum(w)==1 and len(w)==len(G)
        val=[sum(w[j]for j in s)for s in G]
        if accept:
            assert min(w)>0 and 3*min(val)>=1
            passed[k]=G
        else:assert 3*min(val)<1 and 3*max(val)<=1
    assert len(passed)==23
    rep={}
    for orb in weights['orbits']:
        k=orb['representative']
        for mask in orb['masks']:
            assert mask not in rep and mask in passed
            assert iso(passed[k],passed[mask])
            rep[mask]=k
        assert k==rep[k]
    assert sorted(rep)==sorted(passed)
    vs={}
    for k in sorted(set(rep.values())):
        G=passed[k]
        rr=[[3*int(j in N)-1 for j in range(len(G))]for N in G]
        # No row equalities or positive regularizers are assumed here.
        vs[k]=clip(len(G),rr)
        assert vs[k] and all(min(sum(w[j]for j in r)for r in G)>=Q(1,3)for w in vs[k])
    assert {k:len(v)for k,v in vs.items()}=={0:4,5:3,9:4,13:4,27:2,45:4,54:2}
    assert all(tuple(x[selection(5).index(i)] if i in selection(5)else Q()for i in selection(45))in vs[45]for x in vs[5])
    report['vertex_counts']={k:len(v)for k,v in vs.items()}
    for k in (9,13):
        G=passed[k];cell=C[str(k)];S=cell['sites']
        assert S==selection(k)
        root=tuple(map(probabilities,cell['root_capacities']))
        assert set(root)==vs[k]
        stack=[(cell['tree'],root,Q(1))]
        volumes=[]; tests=[]
        while stack:
            branch,v,amount=stack.pop()
            if "profiles"in branch:
                f=list(map(probabilities,branch['profiles']))
                assert len(f)==len(v)==4
                for a,w in zip(f,v,strict=True):
                    assert 2*sum(a)==1 and all(0<=x<=cap for x,cap in zip(a,w,strict=True))
                for i in range(4):
                    for j in range(i+1):
                        # Polarisation from three diagonal evaluations gives an
                        # independent check of the cross-term normalization.
                        s=[u+t for u,t in zip(f[i],f[j],strict=True)]
                        z=(polar(s,s,G)-polar(f[i],f[i],G)-polar(f[j],f[j],G))/2
                        assert z==polar(f[i],f[j],G)
                        tests.append(z)
                volumes.append(amount)
            else:
                i,j=branch['edge']
                assert 0<=i<4 and 0<=j<4 and i!=j
                middle=tuple((u+t)/2 for u,t in zip(v[i],v[j],strict=True))
                for pos,son in zip((i,j),branch['children'],strict=True):
                    stack.append((son,v[:pos]+(middle,)+v[pos+1:],amount/2))
        assert sum(volumes)==1 and len(volumes)=={9:41,13:73}[k]
        assert len(tests)==10*len(volumes) and max(tests)==Q(23,1152)<Q(1,50)
        report['mask'+str(k)]=dict(leaves=len(volumes),normalized_volume=str(sum(volumes)),polar_checks=len(tests),maximum=str(max(tests)))
    for k,I in ((27,{0,1,2,4,5,10,12,14}),(54,{0,1,2,3,4,11,13,15})):
        def f(w):return [t if j in I else Q(0)for j,t in enumerate(w)]
        for x,y in product(vs[k],repeat=2):
            assert sum(f(x))==Q(1,2)
            assert polar(f(x),f(y),passed[k])==Q(1,64)-(x[2]-Q(1,24))*(y[2]-Q(1,24))
    half=Q(1,2);l=Q(1,6)
    T=[core.index(j)for j in canonical]
    G0=[{j for j,b in enumerate(T)if b in passed[0][a]}for a in T]
    def occ(s,t):return (s,l-s,s,l-t,t,l-s,t,l-t,l-t,l-s,s,t)
    assert {tuple(x[j]for j in T)for x in vs[0]}=={occ(s,t)for s,t in product((0,l),repeat=2)}
    for s,t in product((0,l/2,l),repeat=2):
        f=(0,l-s,t,l-t,t,0,0,0,l-t,0,s,0)
        if t<=s<=l/2:assert sum(f)==half and all(0<=a<=b for a,b in zip(f,occ(s,t),strict=True))
        assert polar(f,f,G0)==(s+t)*(l-t)
    X,Y,Z=[tuple(tuple(Q(int(j in pat),6)for j in range(16))for pat in family)for family in
        (((0,5,7,9,13,15),(2,4,7,9,13,15),(1,3,6,11,12,14),(1,3,8,10,12,14)),
         ((0,1,5),(1,2,4),(3,12,14),(3,12,14)),
         ((0,13,15),(2,13,15),(1,3,11),(1,3,8)))]
    assert set(X)==vs[45]
    for i,j in product(range(4),repeat=2):
        for f in (Y,Z):
            assert sum(f[i])==half
            assert all(0<=x<=w for k,(x,w)in enumerate(zip(f[i],X[i])) if k!=1 or f==Z)
        assert Y[i][1]-X[i][1]==(l if i<2 else -l)
        assert 72*polar(Y[i],Y[j],passed[45])==int(i>=2)+int(j>=2)
        assert 72*polar(Z[i],Z[j],passed[45])==(int(i==1 and j<2)+int(j==1 and i<2)+
            2*int((i<2)!=(j<2))+int(i==3 and j>=2)+int(j==3 and i>=2))
    assert Q(1,2)+Q(7,24)-Q(7,24)**2<Q(17,24)
    report['linear_models_checked']=[0,5,27,45,54]
def scalar():
    arrays=((Q(92,9),Q(329,45),Q(124,25),Q(398,125),Q(1248,625)),
            (Q(1248,625),Q(506,625),Q(132,625),Q(1211,5625),Q(1564,1875)))
    for offset,row in enumerate(arrays):
        assert min(row)>0
        for c in range(5):
            x=Q(c,4);t=Q(5+offset,25)+x/25
            q=Q(2,25)/t-t/9
            assert q>Q(1,4)
            assert sum(a*comb(4,i)*x**i*(1-x)**(4-i)for i,a in enumerate(row))==5000*t*t*(Q(6,25)-q*(1+3*(1-t)/2-9*q/2))
    assert (Q(19,48)**2+Q(1,18)**2)/8 < Q(1,50)
    assert Q(13,48)**2/(4*Q(23,25))==Q(4225,211968)<Q(1,50)
    assert Q(1,100)+Q(1,108)<Q(1,50)
    assert Q(1,54)<Q(1,50) and (1-3*Q(7,75))/36==Q(1,50)
    report['bernstein_points']=10
if __name__=="__main__":
    census();reductions();vertices();scalar()
    print(json.dumps(report,indent=2))

