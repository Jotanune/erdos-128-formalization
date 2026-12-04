"""Retarget the active rational directions; only low-cost-cut and disjoint density premises are used."""
from pathlib import Path
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="3"
import json,itertools,sys,math,pickle,gzip
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from collections import defaultdict
from functools import lru_cache
H=Path(__file__).resolve().parents[1];G=H/"global";C=H/"c2_global";ME=H/"c2_marked"
sys.path.insert(0,str(C))
import edge_flags as edge
from global_sdp import ucoeff
from global_sdp import erik
from common2 import masks,graphs
from scipy import sparse
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options")
read=lambda p:json.loads(p.read_bytes())
def store(n,x):(ME/n).write_text(json.dumps(x,default=str,indent=1),"utf-8")
def gz(p):
    with gzip.open(p,"rb") as s:return pickle.load(s)
@lru_cache(None)
def repo():
    grams=gz(G/"gram.pkl.gz");local=gz(C/"localcut.pkl.gz");phys=gz(G/"physical.pkl.gz")
    refs=read(G/"coeff_input_original.json");flags=np.load(C/"edge_flags.npz")["K"]
    bridge=read(H/"audit"/"bridge_tables.json");return grams,local,phys,refs,flags,bridge
def fetch():
    l=[]
    for f in [*(C/n for n in ("fullH_dual.json","upper_dual.json","full_dual.json")),G/"master_EG_489_20000_rules.json",G/"master_GU_24773_1000000_rules.json",C/"ratchet"/"global488_dual.json"]:
        if f.exists():l.extend(read(f))
    return l
def coin(d,k,l):return f"{d},{k},{l}"
def parse_up(key,co):
    refs=repo()[3];bip=True if key.startswith("e2") else refs["rule"+key[1]+"_specs"][int(key[3:])]["is_bip"]
    for b0 in (F(489,20000),F(488,20000),F(24773,1000000),F(243,10000),F(3,125)):
        for d,k in ((F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))):
            for l in map(F,"1/100 1/40 1/20 1/12 1/8 1/5 3/10 1/2 4/5 1/50 1/25 3/50 2/25 1/10 13/100 17/100 11/50 3/10 9/20".split()):
                for cap in (("mantel",F(3197,10000),F(1,2)) if bip else (None,)):
                    if ucoeff(b0,d,k,l,cap)==list(co):return d,k,l,bip
    return None
parse_up=lru_cache(None)(parse_up)
def catalog(b,hi):
    grams,loc,ps,refs,k8,bridge=repo();allrows={}
    def add(key,arr,coeff,den):
        if key not in allrows:allrows[key]=(np.asarray(arr),tuple(map(F,coeff)),int(den))
    def row(key,co,den,r):
        tu=(r["index"],) if r["kind"]=="L" else tuple(r["V"][0]);ident=(key,r["kind"],tu,tuple(co))
        if ident in allrows:return
        if key.startswith("gram_"):
            _,t,i=key.split("_");a=grams[int(t),int(i)];v=np.array(tu,dtype=np.int64)
            if np.max(abs(v.astype(object)))>5*10**5:v=v.astype(object);out=np.asarray(a.toarray().astype(object)@(v[:,None]*v[None,:]).ravel())
            else:out=a@(v[:,None]*v[None,:]).ravel()
            add(ident,out[:,None],co,den)
        else:
            a=ps[key].reshape(410,-1,len(co))
            if r["kind"]=="L":out=a[:,tu[0],:]
            else:
                v=np.array(tu,dtype=object);z=(v[:,None]*v[None,:]).ravel()
                out=np.stack([a[:,:,j].astype(object)@z for j in range(len(co))],axis=1)
            add(ident,out,co,den)
    bank=set()
    for r in fetch():
        key=r["family"];cs=list(map(F,r["coeff"]))
        if key.startswith("gram_"):
            if r["kind"]=="S" and len(r["V"])!=1:continue
            row(key,[1],40320,r)
        elif key in ("nebase","edgesh","nesh","edgebase","v9","v6","k1","v8a","v8b"):
            if r["kind"]=="S" and len(r["V"])!=1:continue
            row(key,[1,-b],40320,r)
        elif key.startswith(("t4_","t3_","e2sos","e2lin")):
            pars=parse_up(key,tuple(cs))
            if pars and (r["kind"]=="L" or len(r["V"])==1):
                d,k,l,bip=pars;row(key,ucoeff(b,d,k,l,hi if bip else None),40320,r)
        elif "," in key:
            name,s=key.rsplit("_",1)
            if name in (*edge.coeffs(),"cut_R_B09","cut_R","variance_edge"):bank.add((name if name!="cut_R_B09" else "cut_R",s))
    for name,s in sorted(bank):
        v=np.array(list(map(int,s.split(","))),dtype=object)
        if name=="cut_R":cs=[-F(2,25),F(1,2),-F(1,2),-F(1,2),F(4,47),0,0]
        elif name=="variance_edge":cs=[-4*b,F(1,2),-F(1,2),0,0,-4*b,4*b]
        else:
            m,n=edge.coeffs()[name];cs=[-4*b,F(1,2),-F(1,2),-m/2,n,0,0]
        z=(v[:,None]*v[None,:]).ravel();ar=np.stack([k8[:,:,j].astype(object)@z for j in range(7)],axis=1)
        add((name,s),ar,cs,40320)
    # Price old discrete cuts after re-establishing the hypotheses at the new target.
    hc=set((int(z[1][0]),F(z[1][1]),z[1][2]) for z in read(C/"halfbank.json"))
    ss=set()
    for r in fetch():
        k=r["family"]
        if k.startswith("HC_"):
            _,h,a,s=k.split("_");hc.add((int(h),F(a),s))
        if k.startswith("cut_") and "," not in k:
            _,h,s=k.split("_");ss.add((int(h),s))
    risk=hi/2-4*b;assert risk>=0
    for h,l,s in sorted(hc):
        e=loc[h];g=grams[6,h];z=np.array([1 if t=="+" else -1 for t in s]);zz=(z[:,None]*z[None,:]).ravel()
        add(("HC",h,str(l),s),np.stack([e.sum(axis=1),e@zz,np.asarray(g.sum(axis=1)).ravel(),g@zz],axis=1),[F(1,4),F(1,4),risk*l/2-2*b,risk/(2*l)-2*b],40320)
    for h,s in sorted(ss):
        z=np.array(list(s));aa=loc[h]@(z[:,None]==z[None,:]).ravel();tot=np.asarray(grams[6,h].sum(axis=1)).ravel()
        add(("mincut",h,s),np.stack([aa,tot],axis=1),[F(1,2),-F(1,25)],40320)
    return allrows
def solve(b,lo,hi,base,hard_gram=False):
    start=__import__("time").monotonic();rs=dict(base);bridge=repo()[-1];cnt=np.array(bridge["counts"]);ed=np.array(bridge["edges"])
    for k in range(38):
        pair=np.stack([ed[:,k],cnt[:,k]],axis=1)
        rs["lower",k]=(pair,(F(1),-lo),28);rs["upper",k]=(pair,(-F(1),hi),28)
    labels=list(rs);ar=np.stack([(a.astype(float)@np.asarray(c,float))/d for a,c,d in rs.values()]);sc=np.maximum(abs(ar).max(axis=1),1e-18)
    conditioning=np.array([128 if label[0].startswith(("HQ4_","S4P_")) else 1 for label in labels]) if hard_gram else 1
    sc=sc/conditioning
    A=sparse.csr_matrix(ar/sc[:,None])
    margin=np.asarray([float(not hard_gram or not lab[0].startswith(("gram_","HQ4_","S4P_"))) for lab in labels])[:,None]
    s=linprog(np.r_[np.zeros(410),-1.],A_ub=sparse.hstack([-A,margin]),b_ub=np.zeros(len(sc)),A_eq=np.r_[np.ones(410),0.][None,:],b_eq=[1.],bounds=[(0,None)]*410+[(None,None)],method="highs",options={"time_limit":36,"threads":1,"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
    name="slab_"+("_".join(str(t).replace("/","d") for t in (b,lo,hi)));res=dict(b=b,lo=lo,hi=hi,rows=len(rs),status=s.message)
    if s.success:
        w=np.maximum(0,-s.ineqlin.marginals/sc);maximum=max(w@ar);res.update(best=float(maximum),active=int(np.sum(w>0)),seconds=__import__("time").monotonic()-start)
        if maximum < -1e-12:
            arr=np.zeros(410,dtype=object);active=[]
            for j in np.flatnonzero(w):
                label=labels[j];a,c,d=rs[label];weight=F(str(w[j]));cd=math.lcm(*(z.denominator for z in c));cc=np.asarray([int(v*cd) for v in c],dtype=object)
                arr+=weight*(a.astype(object)@cc)/F(cd*d);active.append([label,weight])
            if max(arr)<0:res.update(exact=max(arr),active_rows=active,columns=arr.tolist())
    store(name+".json",res);print(name,res.get("best"),res.get("exact"),len(rs),flush=True)
if __name__=="__main__":
    b=F(sys.argv[1]);hi=F(sys.argv[2]);base=catalog(b,hi)
    for l in sys.argv[3:]:solve(b,F(l),hi,base)

