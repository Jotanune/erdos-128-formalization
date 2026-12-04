"""Eight-site anchored moment rows, in the unlabelled order of Eriksson's MIT verifier."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
import itertools, json, sys, hashlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
REF=HERE.parent/"sources"/"second"
sys.path.insert(0,str(REF/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
B=F(489,20000)
M=F(2,5)
T=(F(1,2)-M)/(M*(1-M))
def coeff(g,p):
    A=np.asarray(g,dtype=np.int8);sel=A[p[0],p[3]]*A[p[1],p[2]]
    for i,j in ((0,1),(0,2),(3,1),(3,2)):sel*=1-A[p[i],p[j]]
    q=p[:,sel.astype(bool)];n=q.shape[1];den=p.shape[1]
    if not n:return [0,0,0,0,0]
    edge45=A[q[4],q[5]];edge67=A[q[6],q[7]]
    sig=lambda j:tuple(A[q[i],q[j]] for i in (0,3,1,2))
    def mark(j,pair):
        h=sig(j)
        i,k=pair
        first=1-h[0]-h[1] if i==0 else h[i-1]
        second=1-h[2]-h[3] if k==0 else h[k+1]
        return first*second
    S,T0=(0,1),(0,2)
    def gain(u,v):return int(np.sum(mark(4,u)*mark(5,v)*mark(6,u)*mark(7,v)*edge67))
    flat=sum(gain(u,v) for u,v in (((1,1),(2,2)),((1,2),(2,1)),((1,0),(2,0)),(S,T0)))
    return [n,int(edge45.sum()),int((edge45*A[q[0],q[4]]*A[q[3],q[5]]).sum()),gain(S,T0),flat]
def main():
    types=gen_tf_graphs_up_to(8)[8][1];p=np.array(list(itertools.permutations(range(8))),dtype=int).T
    values=[coeff(g,p) for g in types];assert len(values)==410
    dual=json.loads((REF/"certificates"/"d_star_n8_tight.json").read_text(),parse_float=F)["d_star_410"]
    den=40320
    # Mean energy P=Pr(edge)/2. D4p and Qc both retain the chosen matching roots.
    def rows(b):
        return [(F(e,2)-cx-4*b*q-4*T*T*discount)/den for q,e,cx,discount,_ in values]
    def flat(b):
        return [(F(e,8)-b*q-F(1,4*M*M)*s)/den for q,e,_,_,s in values]
    lhs=rows(B);other=flat(B);av=lambda seq:sum(w*v for w,v in zip(dual,seq))/sum(dual)
    obj=dict(order=8,count=410,source_commit="b4e09ef25b7f0998e0ae1c01c39f795f07902fdb",den=den,b=B,M=M,t=T,
        integer_columns=["root_match","edge45_on_match","cross03_on_match","residual_gain","four_pair_gain"],raw=values,
        convention="Each row is necessary nonnegative under beta>=b and maximum degree <= M; e45/2 denotes edge-on-matching energy.",
        residual_values=lhs,flat_values=other,dual_decimal_total=sum(dual),exact_residual_dual=av(lhs),exact_flat_dual=av(other),root_probability=av([F(v[0],den) for v in values]))
    out=HERE/"moment_rows.json";out.write_text(json.dumps(obj,default=str,indent=1),encoding="utf-8")
    print("types",len(values),"residual",float(av(lhs)),"flat",float(av(other)),"Q",float(obj["root_probability"]),hashlib.sha256(out.read_bytes()).hexdigest())
if __name__=="__main__":main()

