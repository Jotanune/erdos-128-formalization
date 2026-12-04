from match_published import *
from scipy.optimize import linprog
def trial(b,cap,save=False):
    from time import monotonic
    start=monotonic();parts=replay(b,cap=cap,return_parts=True)
    spec=list(parts)
    z=np.array([list(map(float,parts[k])) for k in spec]);norm=np.max(abs(z),axis=1);norm[norm==0]=1
    so=linprog(np.r_[np.zeros(len(z)),1.],A_ub=np.c_[z.T/norm,-np.ones(410)],b_ub=np.zeros(410),A_eq=np.r_[np.ones(len(z)),0][None,:],b_eq=[1.],bounds=[(0,None)]*len(z)+[(None,None)],method="highs")
    mu=[F(max(0,round(v/n*10**13)),10**13) for v,n in zip(so.x,norm)];cols=[sum(m*parts[k][h] for k,m in zip(spec,mu)) for h in range(410)]
    ceil=max(cols);rec=dict(beta=str(b),cap=str(cap),family=list(spec),multipliers=list(map(str,mu)),maximum=str(ceil),decimal=float(ceil),seconds=monotonic()-start)
    print(str(b),str(cap),float(ceil),flush=True)
    if save:
        rec["columns"]=list(map(str,cols));write("global_reweight_"+str(b.numerator)+"_"+str(b.denominator)+"_"+("hybrid" if cap else "original")+".json",rec)
    return rec
if __name__=="__main__":
    for raw in sys.argv[1:]:
        b=F(raw);trial(b,None,True);trial(b,F(1,2),True)
