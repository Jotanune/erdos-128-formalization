"""Exact functional search on any density band without any lower bound on mincut."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import *
def run(b,sections):
    assert b>0
    slabs.oldfetch_c4=slabs.fetch;slabs.fetch=imported
    for l,h in sections:
        assert 8*b<=l<h<=F(1,2)
        base={k:v for k,v in slabs.catalog(b,h).items() if k[0] not in ("mincut","cut_R")}
        for key in extra_names():
            try:_,a,den=regenerate(key,b,l,h)
            except ValueError:continue
            base[(key,)]=(a[:,None],(F(1),),den)
        rec={};old=slabs.store;original=slabs.linprog
        def spy(*args,**kw):
            ans=original(*args,**kw)
            if ans.success:rec["primal"]=[str(x) for x in ans.x[:410]]
            return ans
        slabs.store=lambda n,r:rec.update(r);slabs.linprog=spy
        try:slabs.solve(b,l,h,base)
        finally:slabs.store=old;slabs.linprog=original
        name="world4_"+"_".join(str(z).replace("/","d") for z in (b,l,h))
        put(ROOT/(name+".json"),dict(rec,needs_lower_bound_on_mincut=False))
if __name__=="__main__":
    args=list(map(F,sys.argv[1:]));assert len(args)%2==1
    run(args[0],list(zip(args[1::2],args[2::2])))
