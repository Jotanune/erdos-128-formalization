from catalog import *
from scipy.optimize import linprog
from scipy import sparse
from round3_xy_sdp import decode,targets
import warnings

def witnesses():
    cases=read(ARCH/"round4_cases.json")
    for p in sorted(ARCH.glob("round4_primal_*_*.json")):
        w=read(p);yield p.name,w,decode(cases[w["id"]]["box"])
    for p in sorted(ARCH.glob("round3_jointlaw_cuts_[0-9]*_*.json")):
        w=read(p);yield p.name,w,targets()[w["id"]]

def matrix():
    m=tables()[0];D,dd,_=m[5,0];E,ee,_=m[5,1]
    assert dd==ee==6
    return D,E

def coeffs(h,l,u):
    D,E=matrix();a=np.asarray(h@D).ravel();z=np.asarray(h@E).ravel()
    return np.array([((u-l)*max(0,int(q))+l*int(q)-int(s))/6 for q,s in zip(a,z)],dtype=object)

def separate(p,den,l,u):
    D,E=matrix();n,m=D.shape;t=np.array(p,dtype=float)/den
    rhs=((E-l.__float__()*D)@t).ravel()
    c=np.r_[-rhs,float(u-l)*t];mat=sparse.hstack([D.T,-sparse.eye(m)],format="csr")
    r=linprog(c,A_ub=mat,b_ub=np.zeros(m),bounds=[(-1,1)]*n+[(0,None)]*m,method="highs",options={"time_limit":18,"threads":1})
    if not r.success:return {"status":r.message}
    h=np.rint(r.x[:n]*10000).astype(int);v=coeffs(h,l,u);slack=sum(p*v)/(den*10000)
    return dict(status=r.message,slack=slack,h=h.tolist(),bounds=[l,u],scale=10000,exact=slack<0)

if __name__=="__main__":
    warnings.filterwarnings("ignore",message="Unrecognized options.*")
    out={}
    for name,w,b in witnesses():
        p,d=phi_for(w);r=separate(p,d,*b[0]);out[name]=r;print(name,r.get('slack'),flush=True)
    save("disintegrations.json",out)
