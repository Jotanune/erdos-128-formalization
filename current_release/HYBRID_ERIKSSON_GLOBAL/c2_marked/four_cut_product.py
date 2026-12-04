"""Search products of four-site physical budgets after independently drawing two root pairs."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import sys,itertools,math
from functools import lru_cache
import numpy as np
from disjoint_four import ROOT,tables,prior,read,put,slabs
import range_four_check as audit

@lru_cache(None)
def kernels(t,signs,ind=False):
    G=slabs.graphs()[4][1] if not ind else audit.names.gen_tf_graphs_up_to(4)[4][1]
    result=[]
    for g in G:
        counts=[0,0,0]
        if ind:
            # First choose the unlabelled free pair; add the two root orders and both free orders.
            for u,v in itertools.combinations(range(4),2):
                i,j=[x for x in range(4) if x not in (u,v)]
                if int(g[i][j])!=t:continue
                for a,c in ((i,j),(j,i)):
                    s=signs[int(g[a][u])+2*int(g[c][u])]*signs[int(g[a][v])+2*int(g[c][v])]
                    counts[0]+=2;counts[1]+=2*int(g[u][v])*(1+s);counts[2]+=2*s
        else:
            for a,c,u,v in itertools.permutations(range(4)):
                if int(g[a][c])!=t:continue
                s=signs[int(g[a][u])+2*int(g[c][u])]*signs[int(g[a][v])+2*int(g[c][v])]
                counts[0]+=1;counts[1]+=int(g[u][v])*(1+s);counts[2]+=s
        result.append(tuple(counts))
    return np.array(result,dtype=object)

def features(b,l,h,I,ind=False):
    q={}
    def add(key,v):
        vec=tuple(map(F,v))
        if min(vec)<0<max(vec):q.setdefault(vec,key)
    for t in (0,1):
        for signs in itertools.product((-1,0,1),repeat=4):
            if tuple(-x for x in signs)<signs:continue
            K=kernels(t,signs,ind);mass,mono,pair=K.T
            s="".join("mzp"[x+1] for x in signs);tag=str(t)+"s"+s
            add("cost"+tag,(mono*F(1,4)-I*mass)*F(1,24))
            risk=h/2-4*b;assert risk>=0
            for ell in (F(1,4),F(1,2),F(3,4),F(1),F(3,2),F(2),F(4)):
                v=(mono*F(1,4)+(risk*ell/2-2*b)*mass+(risk/(2*ell)-2*b)*pair)*F(1,24)
                add("hc"+tag+"e"+str(ell).replace("/","d"),v)
    graphs=slabs.graphs()[4][1]
    rho=np.array([F(sum(sum(row) for row in g),12) for g in graphs],dtype=object)
    rho2=np.array([F(sum(g[a][c]*g[u][v] for a,c,u,v in itertools.permutations(range(4))),24) for g in graphs],dtype=object)
    add("dlo",rho-l);add("dhi",h-rho);add("dboth",(h+l)*rho-rho2-l*h)
    for r in (l,(l+h)/2,h):
        add("dsq"+str(r).replace("/","d"),rho2-2*r*rho+r*r)
    # Pointwise type probabilities can also localize the cut budgets.
    for j in range(7):q[tuple(F(int(i==j)) for i in range(7))]="type"+str(j)
    return q
def run(tag,b,I):
    l,h=map(lambda v:F(v.replace("d","/")),tag.split("_")[1:3])
    p,den=prior(tag);Q=tables()[0];M=(p@Q.reshape(410,-1).astype(object)).reshape(7,7)*F(1,70*den)
    features0=features(b,l,h,I);features1=features(b,l,h,I,True);assert features0==features1
    V=np.array(list(features0),dtype=object);names=list(features0.values());R=V.astype(float)
    norm=np.max(abs(R),axis=1);R=R/norm[:,None];scores=R@M.astype(float)@R.T
    i,j=np.triu_indices(len(V));order=np.argsort(scores[i,j]);qs=[]
    # Screen in floating point, then verify every negative or near-zero result exactly.
    for k in order:
        a=i[k];c=j[k]
        if scores[a,c]>1e-12:break
        u,v=V[a],V[c];val=u@M@v
        if val<0:
            verify=audit.tables().reshape(410,-1).astype(object)@np.outer(u,v).ravel()*F(1,70)
            assert sum(p*verify)/den==val
            qs.append(dict(first=names[a],second=names[c],price=val,first_price=M.sum(axis=1)@u,second_price=M.sum(axis=1)@v))
    best=order[0];u,v=V[i[best]],V[j[best]]
    # Integer Gram contraction proves all signs efficiently, including numerically positive pairs.
    rows=[];scale=[]
    for v0 in V:
        d=math.lcm(*(x.denominator for x in v0));rows.append([int(x*d) for x in v0]);scale.append(d)
    mden=math.lcm(*(x.denominator for x in M.ravel()))
    A=np.array(rows,dtype=object);B=np.array([[int(x*mden) for x in z] for z in M],dtype=object);N=(A@B)@A.T
    negatives=int(sum(v0<0 for v0 in N[i,j]));assert negatives==len(qs)
    report=dict(b=b,l=l,h=h,I=I,features=len(V),pairs=len(i),negative=negatives,rows=qs,lowest_normalized_pair=[names[i[best]],names[j[best]]],price=u@M@v,scope="exact contraction for all pairs on this finite marginal; separate graph cases still require certificates")
    put(ROOT/(tag+"_physical_four_pairs_"+str(b).replace("/","d")+".json"),report)
    print(tag,"physical pairs",len(i),negatives,"both positive",sum(z["first_price"]>=0 and z["second_price"]>=0 for z in qs),float(u@M@v),flush=True)
if __name__=="__main__":run(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]))
