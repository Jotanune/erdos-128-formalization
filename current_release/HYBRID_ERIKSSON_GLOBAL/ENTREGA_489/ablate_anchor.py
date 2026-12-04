"""Try to separate the four-site range lift from the entire cone of the other active rows."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
import sys,math,hashlib
import numpy as np
from fractions import Fraction as F
from scipy import sparse
from scipy.optimize import linprog
D=Path(__file__).resolve().parent;H=D.parent
sys.path.insert(0,str(H/"c2_marked"))
import active_transfer as api
from disjoint_four import read,put

def label(k):
    if len(k)==4 and k[1] in ("L","S"):return (k[0],k[1],tuple(k[2]),tuple(map(F,k[3])))
    return tuple(k)

def run(p):
    data=read(p);b,l,h,I=map(F,[data[k] for k in ("b","lo","hi","minimum_cut_cost")])
    api.slabs.oldfetch_c4=api.slabs.fetch
    orig=api.rl.recipes
    def recipes(i):
        d=orig(i);d["diluted"]=(-2*i,F(1,2),-F(1,2),-F(1,2)+2*F(12,491),2*F(443,12275),F(0),F(0));return d
    api.rl.recipes=recipes
    base={};api.fill(base,p,b,l,h,I)
    bridge=api.slabs.repo()[-1];ce,cn=np.array(bridge["edges"]),np.array(bridge["counts"])
    for k in range(38):
        pair=np.stack((ce[:,k],cn[:,k]),axis=1)
        base[("lower",k)]=(pair,(F(1),-l),28);base[("upper",k)]=(pair,(F(-1),h),28)
    rows=[];scale=[];weights=[];lift=[]
    for lab,wt in data["active_rows"]:
        a,c,d=base[label(lab)];cd=math.lcm(*(z.denominator for z in c));cc=np.asarray([int(v*cd) for v in c],dtype=object)
        vec=a.astype(object)@cc;rows.append(vec);scale.append(cd*int(d));weights.append(F(wt));lift.append(lab[0].startswith("LIFT4_"))
    w=np.array(weights,dtype=object);sc=np.array(scale,dtype=object);A=np.stack(rows);is_lift=np.array(lift)
    original=(w/sc)@A;assert list(original)==list(map(F,data["columns"]))
    assert any(lift);rem=A[~is_lift];removed=(w[~is_lift]/sc[~is_lift])@rem
    R=rem.astype(float);norm=np.maximum(np.max(abs(R),axis=1),1.0);R/=norm[:,None]
    # A strictly feasible distribution can be rounded and checked simultaneously on every row.
    sol=linprog(np.r_[np.zeros(410),-1.0],A_ub=sparse.hstack((-sparse.csr_matrix(R),np.ones((len(R),1)))),b_ub=np.zeros(len(R)),A_eq=np.r_[np.ones(410),0.][None,:],b_eq=[1.],bounds=[(0,None)]*410+[(None,None)],method="highs",options={"threads":1,"time_limit":45,"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    out=dict(dual_sha=hashlib.sha256(p.read_bytes()).hexdigest(),source=p.name,active=len(rows),without_lift=len(rem),removed=int(sum(lift)),worst_fixed_before=max(original),worst_fixed_after=max(removed),nonnegative_fixed_hosts=int(sum(q>=0 for q in removed)),numeric_status=sol.message)
    if sol.success:
        masses=np.asarray([max(0,round(float(z)*10**17)) for z in sol.x[:410]],dtype=object);den=sum(masses)
        numer=rem@masses;vals=[F(int(z),int(s)*int(den)) for z,s in zip(numer,sc[~is_lift])]
        if min(vals)>=0:
            lost=A[is_lift]@masses
            out.update(primal_numerators=list(map(int,masses)),denominator=int(den),minimum_remaining=min(vals),lift_prices=[F(int(z),int(s)*int(den)) for z,s in zip(lost,sc[is_lift])],cone_status="separating rational marginal proves no positive combination of remaining active rows has strictly negative price on all hosts")
        else:out.update(rounded_min=min(vals),cone_status="no exact separation for the cone")
    put(D/("ablate_anchor_"+p.stem+".json"),out);print(out.get("cone_status"),out.get("minimum_remaining"),out["nonnegative_fixed_hosts"],flush=True)
if __name__=="__main__":run(H/"c4_master"/sys.argv[1])
