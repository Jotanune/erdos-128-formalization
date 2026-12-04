"""Tighten both stationary four-sample prices with a strengthened residual cut floor and signature overlaps."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]='1'
from lift239_math import *
import numpy as np
from scipy.optimize import linprog
from cap_pair_rows import row
def run():
    a=get(A/(SEAL+'.json'));low,hi=map(F,a['bounds'])
    I=F(a['I']);strong=F(1,25)
    assert F(a['hi'])<F(151,500)
    cols=np.load(H/'c2_global/edge_flags.npz')['K'][:,:,0].astype(object)
    src=get(HERE/'cap_pair_directions.json');keys=sorted({r['family'] for tag in src.values() for r in tag['rows']})
    Cmat=[]
    for key in keys:
        _,c,d=row(key,F(93,250));Cmat.append(np.array([F(int(v),d) for v in c],dtype=object))
    out=[]
    for side,sg,cap in [('negative',-1,-low),('positive',1,hi)]:
        cert=get(A/a[side]['source']);base=np.array(list(map(F,cert['columns'])),dtype=object)
        # Replacing a physical premise i>=I by the stronger one changes only its scalar term.
        z=base.copy()
        for label,w in cert['active_rows']:
            if label[0]!='cut_R':continue
            vec=np.array([int(t) for t in label[1].split(',')],dtype=object)
            z-=2*F(w)*(strong-I)*(cols@np.outer(vec,vec).ravel())/40320
        def optimize(bas):
            # Minimise the worst coefficient after adding any of the valid products.
            mat=np.stack(Cmat,axis=1)
            opt=linprog([0]*len(keys)+[1],A_ub=np.c_[mat.astype(float),-np.ones(410)],b_ub=-np.array(bas,float),bounds=[(0,None)]*len(keys)+[(None,None)],method='highs',options={'threads':1,'parallel':False})
            if not opt.success:return max(bas),[],bas
            weights=[F(float(k)).limit_denominator(10000000) for k in opt.x[:-1]]
            v=bas.copy();rr=[]
            for key,coef,cl in zip(keys,weights,Cmat):
                assert coef>=0
                if coef:
                    v+=coef*cl;rr.append([key,str(coef)])
            return max(v),rr,v
        candidates=[]
        for flag,bb in [(False,base),(True,z)]:
            v,rr,priced=optimize(bb)
            candidates.append((v,flag,rr,priced))
            candidates.append((max(bb),flag,[],bb))
        v,flag,rr,prices=min(candidates,key=lambda u:u[0]);bound=sg*(v+cap)
        out.append(dict(side=side,source_sha=a[side]['sha'],scope=dict(beta='239/10000',density=[a['lo'],a['hi']],cut='1/25',alpha='93/250'),old_max=max(base),new_floor_max=max(z),best=max(prices),endpoint=bound,improvement=max(base)-v,used_floor=flag,positive_weights=rr,prices=list(prices)))
        print(side,float(max(base)),float(max(z)),float(v),len(rr),flush=True)
    emit('lift239_improved_range.json',out)
if __name__=='__main__':run()

