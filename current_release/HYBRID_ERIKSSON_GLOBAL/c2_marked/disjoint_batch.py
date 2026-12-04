"""Separate identical-graph four-site variance using multiple objectives on one LP basis."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[opt]="3"
from fractions import Fraction as F
from pathlib import Path
import math,sys
import numpy as np
from scipy import sparse
from scipy.linalg import eigh
from scipy.optimize._highspy import _core as high
from disjoint_four import tables,probe,ROOT,read,put
import active_transfer as api

def coarse_model(tag,b,floor):
    data=read(ROOT/(tag+"_disjoint_four.json"))
    l,h=map(F,data["density_box"])
    scored=[]
    for path in ROOT.glob("*_*_*.json"):
        seg=path.stem.split("_")
        if len(seg)!=3:continue
        try:a,z=[F(v.replace("d","/")) for v in seg[1:]]
        except ValueError:continue
        if F(1,10)<a<z and "active_rows" in read(path):
            scored.append((abs(a+z-l-h)+abs(z-a-h+l)/3,path))
    api.slabs.oldfetch_c4=api.slabs.fetch
    orig=api.rl.recipes
    def recipes(i):
        d=orig(i);d["diluted"]=(-2*i,F(1,2),-F(1,2),-F(1,2)+2*F(12,491),2*F(443,12275),F(0),F(0));return d
    api.rl.recipes=recipes
    base={}
    for _,path in sorted(scored)[:10]:api.fill(base,path,b,l,h,floor)
    base={k:v for k,v in base.items() if not k[0].startswith(("OB4_","LIFT4_","LR4_"))}
    bridge=api.slabs.repo()[-1];ce,cn=np.array(bridge["edges"]),np.array(bridge["counts"])
    for k in range(38):
        pair=np.stack((ce[:,k],cn[:,k]),axis=1)
        base[("lower",k)]=(pair,(F(1),-l),28);base[("upper",k)]=(pair,(F(-1),h),28)
    return data,l,h,base

def fixed_lp(base):
    ar=np.stack([a.astype(float)@np.array(c,float)/d for a,c,d in base.values()])
    sc=np.maximum(np.max(abs(ar),axis=1),1e-18)
    A=sparse.csr_matrix(np.vstack((np.ones(410),ar/sc[:,None])))
    m=high._Highs()
    for k,v in (("output_flag",False),("threads",1),("solver","simplex"),("simplex_strategy",1),("primal_feasibility_tolerance",1e-9),("dual_feasibility_tolerance",1e-9)):
        assert m.setOptionValue(k,v)==high.HighsStatus.kOk
    lp=high.HighsLp();lp.num_col_=410;lp.num_row_=A.shape[0]
    lp.col_cost_=np.zeros(410);lp.col_lower_=np.zeros(410);lp.col_upper_=np.full(410,high.kHighsInf)
    lp.row_lower_=np.r_[1.,np.zeros(len(base))];lp.row_upper_=np.r_[1.,np.full(len(base),high.kHighsInf)]
    lp.a_matrix_.format_=high.MatrixFormat.kRowwise
    lp.a_matrix_.start_=A.indptr;lp.a_matrix_.index_=A.indices;lp.a_matrix_.value_=A.data
    status=m.passModel(lp);assert status!=high.HighsStatus.kError and m.getNumRow()==A.shape[0],status
    return m,sc

def canonical(v):
    v=np.asarray(v,float);v-=v.mean()
    if np.max(abs(v))<1e-10:return None
    s=np.rint(v/max(abs(v))*24).astype(int);s-=s.min();s//=math.gcd(*s)
    if list(s)>list(max(s)-s):s=max(s)-s
    return tuple(map(int,s))

def run(tag,b,floor):
    if not (ROOT/(tag+"_disjoint_four.json")).exists():probe(tag)
    data,l,h,base=coarse_model(tag,b,floor)
    model,sc=fixed_lp(base);T,e=tables();marg=T.sum(axis=2)
    M=np.array(data["joint"],dtype=object)
    M=np.array([[F(z) for z in row] for row in M],dtype=object)
    mu=M.sum(axis=1);cov=(M-np.outer(mu,mu)).astype(float)
    one=np.ones((7,1));Q=np.linalg.qr(one,mode="complete")[0][:,1:]
    seen={};extremes=[];diagnostics=[]
    def evaluate(v):
        if v is None or v in seen:return
        seen[v]=None;u=np.array(v);obj=marg@u/70
        work=[]
        for sign in (-1,1):
            model.changeColsCost(410,np.arange(410,dtype=np.int32),-sign*obj)
            model.setOptionValue("time_limit",float(model.getRunTime()+18));model.run()
            if model.getModelStatus()!=high.HighsModelStatus.kOptimal:return
            sol=model.getSolution();x=np.array(sol.col_value)
            extremes.append((x@marg)/70)
            work.append((sign*float(obj@x),np.array(sol.row_dual[1:])))
        lo=-work[0][0];hi=work[1][0];avg=float(mu@u)
        rlt=(avg-lo)*(hi-avg)-u@cov@u
        seen[v]=(rlt,work)
        diagnostics.append(dict(contrast=list(v),lower=lo,upper=hi,slack=rlt))
    for k in range(7):evaluate(canonical(np.eye(7)[k]))
    for v in np.linalg.eigh(Q.T@cov@Q)[1].T[::-1][:3]:evaluate(canonical(Q@v))
    if len(extremes)>2:
        # Contrast with a large formal variance relative to observed variation in mean.
        E=np.asarray(extremes);W=np.cov(E.T);W=Q.T@W@Q+np.eye(6)*1e-7
        _,vec=eigh(Q.T@cov@Q,W)
        for v in vec.T[::-1]:evaluate(canonical(Q@v))
    labs=list(base);ranked=sorted((z[0],v,z[1]) for v,z in seen.items() if z is not None)
    outputs=[]
    for idx,(rlt,v,work) in enumerate(ranked[:3]):
        if rlt>=0:break
        u=np.array(v,dtype=object);objective=marg@u;results=[]
        for sign,(estimated,duals) in zip((-1,1),work):
            price=objective*F(sign,70);terms=[]
            for j in np.flatnonzero(duals>0):
                w=F(str(duals[j]/sc[j]));a,c,d=base[labs[j]];L=math.lcm(*(z.denominator for z in c));cc=np.array([int(z*L) for z in c],dtype=object)
                price+=(a.astype(object)@cc)*(w/(int(d)*L));terms.append([labs[j],w])
            results.append(dict(sign=sign,maximum=max(price),weights=terms,all_host_prices=list(price)))
        lo=-results[0]["maximum"];hi=results[1]["maximum"];avg=mu@u;res=(lo+hi)*avg-lo*hi-u@M@u
        if res>=0:continue
        key=tag+"_range_batch"+str(idx)+"_"+str(b).replace("/","d")+".json"
        put(ROOT/key,dict(target=b,l=l,h=h,I=floor,contrast=list(v),bounds=[lo,hi],product_price=res,proofs=results))
        outputs.append(key);print("scalar candidate",key,float(res),flush=True)
    put(ROOT/(tag+"_batch_"+str(b).replace("/","d")+".json"),dict(directions=diagnostics,outputs=outputs,source=tag,target=b,floor=floor))
    print("directions",len(diagnostics),len(outputs),flush=True)
if __name__=="__main__":run(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]))
