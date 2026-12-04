"""Independent free-pair summation and exact physical checks for the four-root cut square."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import sys,math,json,hashlib,itertools
import numpy as np
P=Path(__file__).resolve().parent;H=P.parent;C=H/"c4_master"
sys.path.insert(0,str(H/"c2_physical"/"next"/"fractional"));from verified_columns import embeddings,types,masklist
sys.path.insert(0,str(H/"structural"));from verify_structural import named,true_beta
from functools import lru_cache
@lru_cache(None)
def checked(key,b,hi,I):
    _,h,mode,signs,vector=key.split("_");h=int(h);g=np.array([1 if x=="+" else -1 for x in signs]);v=np.array([int(x) for x in vector.split(".")])
    assert len(g)==len(v)==len(masklist(types()[4][1][h])) and set(signs)<=set("+-")
    if mode=="MC":bias=-I;curv=F(0)
    else:
        ell=F(mode);assert ell>0 and hi>=8*b
        bias=(hi/2-4*b)*ell/2-2*b;curv=(hi/2-4*b)/(2*ell)-2*b
    den=math.lcm(4,bias.denominator,curv.denominator)
    ids,flag,edge=embeddings(4,h);raw=np.zeros(len(ids),dtype=object)
    for (a,c),ee in zip(itertools.combinations(range(4),2),edge):
        j,k=[i for i in range(4) if i not in (a,c)];gg=g[flag[:,a]]*g[flag[:,c]]
        w=(v[flag[:,j]]*v[flag[:,k]]).astype(object)
        coef=int(bias*den)+int(curv*den)*gg.astype(object)+ee.astype(object)*(1+gg)*(den//4)
        raw+=4*w*coef
    z=np.zeros(410,dtype=object);np.add.at(z,ids,raw)
    return [F(int(x),den*40320) for x in z]
def test(tag):
    data=json.loads((C/(tag+"_cut_squares.json")).read_bytes());b=F(data["b"]);hi=F(data["density"][1]);I=F(data["I"])
    from rooted_cut import row
    for r in data["rows"]:
        key=r["family"];_,num,d=row(key,b,hi,I)
        assert [F(int(v),d) for v in num]==checked(key,b,hi,I)
    out={"compared":410*len(data["rows"]),"integer_lift":"unordered exterior pair with four labelings; root embeddings from the independent enumerator","differences":0}
    (C/(tag+"_cut_squares_replay.json")).write_text(json.dumps(out,indent=2),"utf8");print(out)
if __name__=="__main__":test(sys.argv[1])
