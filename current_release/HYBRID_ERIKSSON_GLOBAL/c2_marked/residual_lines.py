"""Two exact global majorants for the mincut of a triangle-free edge antineighbourhood."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import slabs,cm,F,ROOT,put,read
import numpy as np,sys,math
from fractions import Fraction as Q
def line(x,f,y,g):
    s=(g-f)/(y-x);return f-s*x,s
def recipes(I):
    a=F(1,25);u=F(2,47)
    bp={"flat":(u,0),"low":line(4*a,a,F(1243,5000),u),"high":line(F(3197,10000),u,F(2,5),a),"random":(F(0),F(1,4))}
    return {key:(-2*I,F(1,2),-F(1,2),-F(1,2)+2*s,2*f,F(0),F(0)) for key,(f,s) in bp.items()}
def price(p,I):
    K=slabs.repo()[4];K0=np.tensordot(p,K,axes=(0,0));out=[]
    for mode,c in recipes(I).items():
        mat=(K0@np.array(c,float)).reshape(10,10)/40320
        vals,V=np.linalg.eigh((mat+mat.T)/2)
        for v,z in zip(vals,V.T):
            if v>=-5e-14:break
            w=np.rint(z*100000).astype(np.int64)
            if w[np.flatnonzero(w)[0]]<0:w=-w
            out.append((float(v),mode,w.tolist()))
    return out
def coefficient(mode,v,I):
    assert len(v)==10 and all(abs(x)<=100000 for x in v)
    c=recipes(I)[mode];den=math.lcm(*(F(k).denominator for k in c));cc=np.array([int(k*den) for k in c],dtype=object)
    K=slabs.repo()[4];w=np.array(v,dtype=object);raw=(K.astype(object)@cc)@(w[:,None]*w[None,:]).ravel()
    return raw,den*40320
def test(tag,I):
    p=ROOT/(tag+"_primal.npz")
    if p.exists():vv=np.load(p)["primal"]
    else:vv=read(ROOT/(tag+".json"))["primal"]
    v=[max(F(0),F.from_float(float(w))) for w in vv];d=math.lcm(*(w.denominator for w in v));z=np.array([int(w*d) for w in v],dtype=object);ws=int(sum(z))
    out=[]
    for fl,mode,w in price(np.array([float(i/ws) for i in z]),I):
        num,den=coefficient(mode,w,I);flat,od=coefficient("flat",w,I)
        val=F(int(z@num),ws*den*10**10);old=F(int(z@flat),ws*od*10**10)
        if val<0:out.append(dict(mode=mode,v=w,price=val,flat=old))
    put(ROOT/(tag+"_residual_lines.json"),dict(primal=tag,floor=I,rows=out))
    print(tag,[(s["mode"],float(s["price"]),float(s["flat"])) for s in out],flush=True)
if __name__=="__main__":
    for tag in sys.argv[2:]:test(tag,F(sys.argv[1]))
