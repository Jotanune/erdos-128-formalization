"""Identify the certified four-site contrast as low-order densities by Boolean Möbius inversion."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from range_four_check import tables,get,C,names
from fractions import Fraction as F
import itertools,math,json,sys
def label(seq):
    return {(): "one",(1,1):"edge",(1,1,1,1):"two_disjoint_edges",(1,1,2):"two_edge_path",
       (1,1,1,3):"claw",(1,1,2,2):"three_edge_path",(2,2,2,2):"four_cycle"}[tuple(x for x in sorted(seq) if x)]
def shape(edges):
    deg=[0]*4
    for i,j in edges:deg[i]+=1;deg[j]+=1
    return label(deg)
def main():
    key="2bdebaa4573ae228d2d1ee9a347196926789d118b5fbc3835f8f8cc8155ea27d";v=get(C/"anchors"/(key+".json"))["contrast"];gs=names.gen_tf_graphs_up_to(4)[4][1];E=list(itertools.combinations(range(4),2));cost={}
    for i,g in enumerate(gs):cost[label([sum(t) for t in g])]=v[i]
    co={};multiplicities={}
    for d in range(5):
        for edges in itertools.combinations(E,d):
            if any(set(itertools.combinations(t,2))<=set(edges) for t in itertools.combinations(range(4),3)):continue
            kind=shape(edges)
            a=sum((-1)**(d-j)*cost[shape(T)] for j in range(d+1) for T in itertools.combinations(edges,j))
            if kind in co:assert co[kind]==a
            co[kind]=a;multiplicities[kind]=multiplicities.get(kind,0)+1
    # Compare on every labelled triangle-free four-graph. Check homomorphism evaluations on
    # unevenly weighted cyclic examples exactly, sampling vertices with replacement.
    for d in range(5):
        for edges in itertools.combinations(E,d):
            if any(set(itertools.combinations(t,2))<=set(edges) for t in itertools.combinations(range(4),3)):continue
            assert cost[shape(edges)]==sum(co[shape(t)] for j in range(d+1) for t in itertools.combinations(edges,j))
    coef={k:co[k]*m for k,m in multiplicities.items()};tests=[]
    for n in (5,7,9):
        w=[F(1+((2*j+1)%4),sum(1+((2*i+1)%4) for i in range(n))) for j in range(n)]
        adj=lambda i,j:((i-j)%n in (1,n-1));de=[sum(w[j]*adj(i,j) for j in range(n)) for i in range(n)]
        rho=sum(a*b for a,b in zip(w,de))
        common=lambda i,j:sum(w[k]*adj(i,k)*adj(j,k) for k in range(n))
        moments=dict(one=F(1),edge=rho,two_disjoint_edges=rho**2,two_edge_path=sum(a*b*b for a,b in zip(w,de)),claw=sum(a*b**3 for a,b in zip(w,de)),three_edge_path=sum(w[i]*w[j]*de[i]*de[j]*adj(i,j) for i in range(n) for j in range(n)),four_cycle=sum(w[i]*w[j]*common(i,j)**2 for i in range(n) for j in range(n)))
        direct=sum(math.prod(w[k] for k in a)*cost[shape([e for e in E if adj(a[e[0]],a[e[1]])])] for a in itertools.product(range(n),repeat=4))
        assert direct==sum(coef[k]*p for k,p in moments.items());tests.append([n,str(direct)])
    record=dict(contrast=v,induced_values=cost,mobius=co,labelled_multiplicity=multiplicities,homomorphism_coefficients=coef,physical_exact=tests)
    (C/"four_contrast_identity.json").write_text(json.dumps(record,indent=2),"utf8");print(coef,flush=True)
if __name__=="__main__":main()
