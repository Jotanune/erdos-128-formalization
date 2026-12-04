from pathlib import Path
import os,json,sys,inspect,gzip,pickle,time,math,hashlib
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options")
H=Path(__file__).resolve().parents[1];C=H/"c2_global";ME=H/"c2_marked"
sys.path.insert(0,str(C))
import edge_flags as edge,halfcut,trial,replay
from global_sdp import ucoeff
from export_sos import build_raw
read=lambda p:json.loads(p.read_bytes())
def column(r,mat):
    co=tuple(map(F,r["coeff"]));den=math.lcm(*(z.denominator for z in co))
    c=np.array([int(z*den) for z in co],dtype=object)
    if r["kind"]=="L":
        A=mat.reshape(410,-1,len(co))[:,int(r["index"]),:];return A.astype(object)@c,den*r["den"]
    v=np.asarray(r["V"],dtype=object);assert v.ndim==2
    z=(v.T@v).ravel()
    if sparse.issparse(mat):
        mm=mat.tocoo();n=np.zeros(410,dtype=object);np.add.at(n,mm.row,mm.data.astype(object)*z[mm.col])
        assert len(c)==1;return n*c[0],den*r["den"]
    a=mat.reshape(410,len(z),len(co));w=(z[:,None]*c).ravel()
    return a.reshape(410,-1).astype(object)@w,den*r["den"]
def reprice(b):
    start=time.monotonic();key=str(b).replace("/","d");pack=read(ME/("retarget_"+key+".json"));rules=pack["rules"]
    edge.T=halfcut.T=trial.T=b
    extra=replay.generated(rules,F(151,500),F(3197,10000))
    with gzip.open(H/"global"/"master_EG_489_20000_catalog.pkl.gz","rb") as s:tables=pickle.load(s)[2]
    allnew={**tables,**extra};raw=build_raw();cols=[]
    for r in rules:
        k=r["family"]
        if k in allnew:
            n,d=allnew[k];assert r["coeff"]==["1"] and d==r["den"] and int(r["index"])==0;cols.append((n.astype(object),d))
        else:cols.append(column(r,raw[k]))
    x0=np.zeros(410,dtype=object)
    for r,(v,d) in zip(rules,cols):x0+=v*(F(r["weight"])/d)
    assert list(map(F,pack["ceilings"]))==list(x0)
    z=np.stack([np.asarray(v,float)/int(d) for v,d in cols]);norm=np.maximum(abs(z).max(axis=1),1e-25);n=len(cols);a=z/norm[:,None]
    rr=linprog(np.r_[np.zeros(n),1.],A_ub=np.c_[a.T,-np.ones(410)],b_ub=np.zeros(410),A_eq=np.r_[np.ones(n),0][None,:],b_eq=[1.],bounds=[(0,None)]*n+[(None,None)],method="highs",options={"threads":1,"time_limit":36,"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    assert rr.success
    ws=[F(str(w/s)) for w,s in zip(rr.x[:n],norm)];v=np.zeros(410,dtype=object);active=[]
    for w,r,(x,d) in zip(ws,rules,cols):
        assert w>=0
        if w:active.append(dict(r,weight=str(w)));v+=x*(w/d)
    res=dict(target=str(b),scope=pack["scope"],domain=pack["domain"],terms=len(active),worst=str(max(v)),negative=sum(x<0 for x in v),rules=active,ceilings=list(map(str,v)),baseline=str(max(x0)),seconds=time.monotonic()-start)
    (ME/("repriced_"+key+".json")).write_text(json.dumps(res,indent=1),"utf8")
    print(b,len(active),res["negative"],float(max(v)),flush=True)
if __name__=="__main__":
    for b in sys.argv[1:]:reprice(F(b))

