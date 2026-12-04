"""Independent exact checker for all four Vega(2,mu,nu) at degree 13/38.

No producer or research module is imported. Graphs are reconstructed from
the fixed pentagon and external six-cycle. For the clipped 12-type degree
polytopes, vertices are independently enumerated by active supports of size
at most three, not by the producer's edge clipping algorithm.
"""
from fractions import Fraction as F
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
C=F(13,38)


def full_vega_two():
    names=['v0','v1','v2','v3','v4','a','b','c','u','v','w','x','y']
    adj={v:set() for v in names}
    def edge(u,v):
        adj[u].add(v);adj[v].add(u)
    for cyc in (['v0','v2','v4','v1','v3'],['a','v','c','u','b','w']):
        for i in range(len(cyc)):edge(cyc[i],cyc[(i+1)%len(cyc)])
    edge('x','y')
    for u in ('a','b','c'):edge('x',u)
    for u in ('u','v','w'):edge('y',u)
    for core,outer in ((('v0','v1'),('a','u')),(('v2','v3'),('b','v')),(('v4',),('c','w'))):
        for u in core:
            for v in outer:edge(u,v)
    return adj


def bareiss_det(A):
    n=len(A);B=[r.copy() for r in A];previous=1;sign=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if B[i][k]),None)
        if pivot is None:return 0
        if pivot!=k:B[k],B[pivot]=B[pivot],B[k];sign=-sign
        p=B[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                numerator=p*B[i][j]-B[i][k]*B[k][j]
                assert numerator%previous==0
                B[i][j]=numerator//previous
            B[i][k]=0
        previous=p
    return sign*B[-1][-1]


def solve(A,b):
    n=len(A)
    M=[[F(x) for x in row]+[F(rhs)] for row,rhs in zip(A,b)]
    for j in range(n):
        pivot=next((i for i in range(j,n) if M[i][j]),None)
        if pivot is None:return None
        M[j],M[pivot]=M[pivot],M[j]
        p=M[j][j]
        for col in range(j,n+1):M[j][col]/=p
        for i in range(n):
            if i==j:continue
            a=M[i][j]
            if a:
                for col in range(j,n+1):M[i][col]-=a*M[j][col]
    return tuple(M[i][-1] for i in range(n))


def matvec(A,w):return [sum(a*b for a,b in zip(row,w)) for row in A]


def enumerate_polytope(A,omega,k):
    n=len(A);slack=F(k)-C*sum(omega)
    assert slack>0
    raw=[]
    for j in range(n):
        degrees=[C+(slack/omega[j] if i==j else 0) for i in range(n)]
        w=solve(A,degrees)
        assert w is not None and sum(w)==1
        raw.append(w)
    # Only coordinates negative at a raw simplex vertex can give a
    # nonredundant weight-nonnegativity cut in theta coordinates.
    cut_indices=[i for i in range(n) if min(w[i] for w in raw)<0]
    cuts=[tuple(w[i] for w in raw) for i in cut_indices]
    theta_vertices=set()
    # With m cuts, a vertex has at most m+1 positive theta coordinates.
    assert len(cuts)<=2
    for support_size in range(1,len(cuts)+2):
        for support in combinations(range(n),support_size):
            for active in combinations(range(len(cuts)),support_size-1):
                equations=[[F(1)]*support_size]+[[cuts[a][j] for j in support] for a in active]
                values=solve(equations,[F(1)]+[F(0)]*(support_size-1))
                if values is None or min(values)<0:continue
                theta=tuple(values[support.index(j)] if j in support else F(0) for j in range(n))
                if any(sum(a*b for a,b in zip(cut,theta))<0 for cut in cuts):continue
                theta_vertices.add(theta)
    weights={tuple(sum(theta[j]*raw[j][i] for j in range(n)) for i in range(n)) for theta in theta_vertices}
    assert weights and all(min(w)>=0 and sum(w)==1 for w in weights)
    return weights,cut_indices,raw


def audit(doc,input_name,hash_value):
    assert F(doc['threshold'])==C
    labels=doc['labels'];n=len(labels)
    graph=full_vega_two()
    A=[[int(v in graph[u]) for v in labels] for u in labels]
    assert doc['adjacency']==A
    assert all(A[i][j]==A[j][i] for i in range(n) for j in range(n))
    assert all(not(A[i][j] and A[i][h] and A[j][h]) for i in range(n) for j in range(i) for h in range(j))
    determinant=bareiss_det(A);assert determinant!=0
    omega=doc['omega'];k=doc['k']
    assert sum(omega)==doc['sum_omega'] and matvec(A,omega)==[k]*n and min(omega)>0
    expected,cuts,raw=enumerate_polytope(A,omega,k)
    scale=doc['scale'];vertices=doc['vertices']
    listed={tuple(F(x,scale) for x in w) for w in vertices}
    assert len(listed)==len(vertices) and listed==expected
    profiles=doc['profiles_at_vertices'] if 'profiles_at_vertices' in doc else doc['winner']['profiles']
    assert len(profiles)==len(vertices)
    for w,f in zip(vertices,profiles):
        assert all(isinstance(x,int) for x in w+list(f))
        assert sum(w)==scale and sum(f)*2==scale
        assert all(0<=x<=cap for x,cap in zip(f,w))
        assert min(matvec(A,[F(x,scale) for x in w]))>=C
    edges=[(i,j) for i in range(n) for j in range(i+1,n) if A[i][j]]
    maximum=0;maximum_pair=None
    for a,f in enumerate(profiles):
        for b,g in enumerate(profiles):
            polar=sum(f[i]*g[j]+g[i]*f[j] for i,j in edges)
            if polar>maximum:maximum,maximum_pair=polar,[a,b]
    expected_max=doc['maximum_twice_polar'] if 'maximum_twice_polar' in doc else doc['winner']['maximum_twice_polar']
    assert maximum==expected_max
    bound=F(maximum,2*scale*scale)
    asserted=doc['polar_bound'] if 'polar_bound' in doc else doc['winner']['bound']
    assert bound==F(asserted)<F(1,50)
    return {'input':input_name,'sha256':hash_value,'labels':labels,'types':n,
            'determinant_by_integer_Bareiss':determinant,'k':k,'sum_omega':sum(omega),
            'threshold':str(C),'raw_simplex_vertices':len(raw),
            'nonredundant_nonnegative_weight_cuts':[labels[i] for i in cuts],
            'independent_polytope_vertex_enumeration_count':len(expected),
            'all_listed_vertices_and_only_those_verified':True,
            'all_profiles_feasible':True,'polar_pairs_checked':len(profiles)**2,
            'scale':scale,'maximum_twice_polar':maximum,'maximizing_pair':maximum_pair,
            'bound':str(bound),'strict_margin_to_1_50':str(F(1,50)-bound),'accepted':True}


def check_degree_profiles(path):
    data = json.loads(path.read_bytes())
    variants = [("y","v3"), (), ("y",), ("v3",)]
    orders = [11, 13, 12, 12]
    vertex_counts = [11, 13, 32, 32]
    maxima = ["3/152", "27/1444", "27/1444", "27/1444"]
    assert __debug__ and len(data) == len(variants)
    names = set(full_vega_two())
    receipts = []
    for doc, deleted, order, count, bound in zip(data, variants, orders, vertex_counts, maxima):
        assert len(doc["labels"]) == order and set(doc["labels"]) == names.difference(deleted)
        assert len(doc["omega"]) == order and len(doc["vertices"]) == count
        assert doc["k"] == 12-len(deleted) and doc["sum_omega"] == 3*doc["k"]-1
        assert isinstance(doc["scale"], int) and doc["scale"] > 0
        assert all(len(w)==order for w in doc["vertices"]+doc["profiles_at_vertices"])
        result = audit(doc, path.name, sha256(path.read_bytes()).hexdigest())
        assert result["bound"] == bound
        assert result["independent_polytope_vertex_enumeration_count"] == count
        receipts.append(result)
    assert sum(r["polar_pairs_checked"] for r in receipts) == 2338
    return receipts

if __name__ == "__main__":
    print(json.dumps(check_degree_profiles(Path(__file__).with_name("vega-degree.json")), indent=2))
