"""Adaptively choose a small LP and four-dimensional Gram subspaces. Export only tested rational prices."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import sys,time
import numpy as np
from scipy.optimize import linprog
import c6_window as c6
import compressed_gram
from c5_floor import ROOT,read,put,slabs,cw

class RestrictedMaster:
    def __init__(self,prior):
        self.prior=prior
        self.last_active=np.array([],dtype=int)
    def __call__(self,c,**kwargs):
        mat=kwargs.pop("A_ub").tocsr()
        rhs=kwargs.pop("b_ub")
        n=mat.shape[0]
        scores=mat@np.r_[self.prior,0.]-rhs
        work=set(np.argsort(-scores)[:640])
        # Include the 76 fixed density rows, whose indices move when adding squares.
        work.update(range(n-76,n))
        best=None
        for step in range(12):
            idx=np.array(sorted(work))
            options=dict(kwargs["options"],time_limit=14,threads=1)
            args=dict(kwargs,options=options)
            ans=linprog(c,A_ub=mat[idx],b_ub=rhs[idx],**args)
            if not ans.success:
                if best is None:return ans
                break
            viol=np.asarray(mat@ans.x-rhs)
            weights=np.zeros(n);weights[idx]=ans.ineqlin.marginals
            ans.ineqlin.marginals=weights;ans.ineqlin.residual=-viol
            best=ans
            if ans.x[-1]<-1e-9 or np.max(viol)<2e-9:break
            extra=[j for j in np.argsort(-viol)[:145] if viol[j]>2e-9 and j not in work]
            if not extra:break
            if len(work)>1300:
                work=set(np.flatnonzero(weights<-1e-11))|set(idx[np.argsort(-viol[idx])[:420]])
            work.update(extra)
        self.prior=best.x[:-1].copy()
        print("working rows",len(idx),"of",n,"residual",float(np.max(viol)),"margin",best.x[-1],flush=True)
        return best

def run(b,I,tag,points,hard_gram=False):
    original=cw.solve_window
    recipes=c6.rl.recipes
    def recipes_with_dilution(floor):
        out=recipes(floor);a,d=F(443,12275),F(12,491)
        out["diluted"]=(-2*floor,F(1,2),-F(1,2),-F(1,2)+2*d,2*a,F(0),F(0))
        return out
    c6.rl.recipes=recipes_with_dilution
    def with_oracle(b,l,h,name,archive,seed,new):
        def distance(path):
            parts=path.name.split("_")
            try:
                lo,hi=[F(s.replace("d","/")) for s in parts[1:3]]
            except (ValueError,ZeroDivisionError):return 10.
            return float(abs((lo+hi-l-h)/2)+abs((hi-lo)-(h-l))/4)
        options=sorted((p for p in ROOT.glob("*_primal.npz") if p.name.startswith(("c8warm","c8hard","floor239central_","c6mid239","c5window2397_","c8central239_"))),key=lambda path:(distance(path),-path.stat().st_mtime))
        p0=np.load(options[0])["primal"];seeded=list(archive)
        for path in options[:3]:
            d=path.with_name(path.name.replace("_primal.npz","_directions.json"))
            if d.is_file():seeded.extend(read(d)[-180:])
        for path in ROOT.glob("*_compressed_gram.json"):seeded.extend(read(path)["directions"])
        old=slabs.linprog
        if tag.startswith("c8warm"):
            from warm_simplex import WarmMaster
            slabs.linprog=WarmMaster(p0)
        else:slabs.linprog=RestrictedMaster(p0)
        def cones(p,base):
            directions,log=compressed_gram.propose(p,base,l,h,b,I)
            print("cones",log["status"],log["generated"],flush=True);return directions
        def all_seed():
            yield from seed()
            if hard_gram:
                from fractional_root import row
                assert read(ROOT/"fractional_root_gate.json")["differences"]==0
                for path in ROOT.glob("*_fractional_root.json"):
                    for r in read(path)["rows"]:yield row(r["family"],b,h,I)
                gate=ROOT/"product_gate.json"
                if gate.is_file():
                    from product_check import production
                    rec=read(gate);assert rec["differences"]==0 and len(rec["physical"])==6
                    for key in rec["keys"]:yield production(key,b)
                from range_four_check import get,lifted
                for path in (ROOT/"anchors").glob("*.json"):
                    if len(path.stem)!=64:continue
                    rec=get(path)
                    if F(rec["lo"])<=l<h<=F(rec["hi"]) and b>=F(rec["b"]) and I>=F(rec["I"]):
                        key="LIFT4_"+path.stem;v=lifted(key,b,l,h,I)
                        den=__import__("math").lcm(*(z.denominator for z in v))
                        yield key,np.array([int(z*den) for z in v],dtype=object),den
                for p in ROOT.glob("c8*_*_*.json"):
                    if p.name.count("_")!=2 or not p.name.split("_")[-1][0].isdigit():continue
                    for lab,mu in read(p).get("active_rows",[]):
                        if len(lab)==1 and lab[0].startswith("FRC4_"):yield row(lab[0],b,h,I)
        def all_new(p,it):
            yield from new(p,it)
            if hard_gram and it%2==0:
                from fractional_root import row,proposals
                for k,vals in proposals(p,b,h,I,10):yield row(k,b,h,I)
        try:return original(b,l,h,name,seeded,all_seed,all_new,cones,hard_gram,14 if hard_gram else 10)
        finally:slabs.linprog=old
    cw.solve_window=with_oracle
    c6.campaign(b,I,tag,points)
if __name__=="__main__":run(F(sys.argv[1]),F(sys.argv[2]),sys.argv[3],list(map(F,sys.argv[4:])),sys.argv[3].startswith(("c8hard","c8warm")))
