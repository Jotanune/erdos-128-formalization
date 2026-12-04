from portfolio import *
from scipy import sparse
import scipy.linalg

def master(key,guess=600):
    cs=domains()[key];b=cs["box"];bank={};labs=[];rows=[]
    for tag,a in candidates(key,cs,b):
        rr=dual.verify(a,True);bank[tag]=rr;labs.append(tag);rows.append(np.array(rr,dtype=float)*1e-14)
    for l,row in open_rows(b,True):rows.append(row);labs.append(l)
    mat=np.stack(rows);norm=np.maximum(mat.max(axis=1),1e-18);R=np.maximum(mat/norm[:,None],-300)
    co=catalog(clip(b),"E");co.update(hparams())
    # Restrict rows by dual pricing, so the LP always includes every type.
    chosen=np.r_[np.arange(len(bank)),np.arange(len(bank),min(len(R),len(bank)+30))]
    records=[];start=time.monotonic()
    for it in range(24):
        r=sparse.csr_matrix(R[chosen].T);obj=np.r_[np.zeros(len(chosen)),1.]
        sol=linprog(obj,A_ub=sparse.hstack([r,-np.ones((1031,1))]),b_ub=np.zeros(1031),A_eq=np.r_[np.ones(len(chosen)),0][None,:],b_eq=[1.],bounds=[(0,None)]*len(chosen)+[(None,None)],method="highs-ds",options={"threads":1,"time_limit":24,"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
        if not sol.success:records.append(dict(status=sol.message));break
        z=np.maximum(sol.x[:-1],0);upper=z@R[chosen];p=np.maximum(0,-sol.ineqlin.marginals);p=p/p.sum()
        scores=R@p;order=np.argsort(scores);v=float(upper.max());records.append(dict(s=v,n=len(chosen),min=float(scores[order[0]])))
        if v< -1e-10:
            upper=np.zeros(1031,dtype=object);items=[]
            for j in np.flatnonzero(z>0):
                idx=chosen[j];w=F(round(z[j]/norm[idx]*10**16),10**16);tag=labs[idx]
                if not w:continue
                if tag in bank:arr=[F(int(q),10**14) for q in bank[tag]]
                else:arr=cert_column(tag,b,co)
                upper+=np.array(arr,dtype=object)*w;items.append((tag,w))
            if max(upper)<0:
                out=dict(upper=max(upper),weights=items,box=b,key=key,coverage=cs.get("members",[]),records=records);save("cert_polish_"+key+".json",out);break
        new=[i for i in order if i not in set(chosen) and scores[i]<v-1e-8][:30]
        if not new:break
        chosen=np.r_[chosen,new]
    save("polish_"+key+".json",dict(records=records,seconds=time.monotonic()-start,box=b,starting_rows=len(R)))
    print("polish",key,records[-1],time.monotonic()-start,flush=True)
if __name__=="__main__":
    warnings.filterwarnings("ignore",message="Unrecognized options.*")
    for key in sys.argv[1].split(","):master(key)

