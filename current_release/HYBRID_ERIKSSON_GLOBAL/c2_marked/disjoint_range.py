"""Derive scalar bounds on a four-vertex contrast from a restricted, valid flag LP."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from disjoint_four import tables,ROOT,F,np,read,put,prior
import active_transfer as at
from scipy.optimize import linprog
import math,sys,hashlib
from pathlib import Path

def run(tag,b,floor):
    T,e=tables();data=read(ROOT/(tag+"_disjoint_four.json"));l,h=map(F,data["density_box"])
    u=np.array(data["contrast"],dtype=int);objective=T.sum(axis=2)@u
    parents=[]
    for f in ROOT.glob("*_*_*.json"):
        seg=f.name.split("_")
        if len(seg)!=3 or not seg[2][0].isdigit():continue
        try:lo,hi=F(seg[1].replace("d","/")),F(seg[2][:-5].replace("d","/"))
        except (ValueError,ZeroDivisionError):continue
        if F(8,100)<=lo<hi and "active_rows" in read(f):
            parents.append((abs(lo+hi-l-h)+abs(hi-lo-h+l)/3,f))
    at.slabs.oldfetch_c4=at.slabs.fetch
    base={}
    for _,path in sorted(parents)[:7]:at.fill(base,path,b,l,h,floor)
    base={k:v for k,v in base.items() if not k[0].startswith(("OB4_","LIFT4_"))}
    # The 4-type on the first four positions is independent of the free edge.
    bridge=at.slabs.repo()[-1];ce,cn=np.array(bridge["edges"]),np.array(bridge["counts"])
    for k in range(38):
        pair=np.stack((ce[:,k],cn[:,k]),axis=1)
        base[("lower",k)]=(pair,(F(1),-l),28);base[("upper",k)]=(pair,(F(-1),h),28)
    labs=list(base);ar=np.stack([a.astype(float)@np.array(c,float)/d for a,c,d in base.values()]);sc=np.maximum(np.max(abs(ar),axis=1),1e-18)
    results=[]
    for sg in (-1,1):
        s=linprog(-sg*objective/70,A_ub=-ar/sc[:,None],b_ub=np.zeros(len(base)),A_eq=np.ones((1,410)),b_eq=[1.],bounds=(0,None),method="highs",options={"threads":1,"time_limit":25,"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not s.success:
            print("range solver",tag,sg,s.message,flush=True);return
        price=objective.astype(object)*(F(sg,70));terms=[]
        for j in np.flatnonzero(s.ineqlin.marginals<0):
            w=F(str(-s.ineqlin.marginals[j]/sc[j]));a,c,d=base[labs[j]];L=math.lcm(*(x.denominator for x in c));cc=np.array([int(x*L) for x in c],dtype=object)
            price+=a.astype(object)@cc*(w/(d*L));terms.append([labs[j],w])
        maximum=max(price)
        results.append(dict(sign=sg,maximum=maximum,weights=terms,all_host_prices=list(price)))
    low=-results[0]["maximum"];high=results[1]["maximum"];M=np.array([[F(z) for z in v] for v in data["joint"]]);mu=M.sum(axis=1)
    conditional=M@u;local_low=conditional-low*mu;local_high=high*mu-conditional;z=mu@u;second=u@M@u
    rlt=(low+high)*z-low*high-second
    put(ROOT/(tag+"_range_"+str(b).replace("/","d")+".json"),dict(target=b,l=l,h=h,I=floor,contrast=u.tolist(),bounds=[low,high],minimum_marked_price=min(min(local_low),min(local_high)),product_price=rlt,proofs=results,scope="only bounds on the four-site contrast under the fixed density and cut premises; not a density exclusion"))
    print(tag,"physical range",float(low),float(high),"price",float(min(min(local_low),min(local_high))),float(rlt),flush=True)
if __name__=="__main__":run(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]))
