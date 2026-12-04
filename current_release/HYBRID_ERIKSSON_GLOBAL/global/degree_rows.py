from common import *
from realizability import extension_cache,code
def degree_rows(b=T,hi=F(919,2500)):
    # Seven labelled roots with a free eighth site, averaged over compatible root automorphisms.
    # D(root_i) has bounds [4b,919/2500] after the maximizer reduction.
    perms=np.array(list(itertools.permutations(range(7))),dtype=np.int16)
    rec=json.loads((D.parent/"structural"/"moment6.json").read_text())
    X=np.array(rec["n8raw"],dtype=np.int64)
    for k in (F(0),F(1,250),F(1,125),F(2,125)):
        a=[-4*b+4*F(125,144)*k*k,F(1,2),-1,-8*F(125,144)*k];l=math.lcm(*(F(z).denominator for z in a))
        yield "matching_tangent_"+str(k),X@np.array([int(z*l) for z in a],dtype=np.int64),l*rec["n8den"]
    for h,tab in extension_cache().items():
        A=np.array(graphs()[7][1][h],dtype=np.int32);pc=code(A,perms);aut=perms[pc==pc[0]];tot=tab.sum(axis=1)
        distinct={min((int(i) for i in aut[:,j])) for j in range(7)}
        for j in distinct:
            obs=tab[:,[k for k in range(128) if k>>j&1]].sum(axis=1)
            for tag,sgn,y in (("lo",1,4*b),("hi",-1,hi)):
                yield f"degree_{tag}_{h}_{j}",sgn*(obs*y.denominator-tot*y.numerator),len(aut)*8*y.denominator


