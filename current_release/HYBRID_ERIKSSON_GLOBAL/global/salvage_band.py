from match_published import *
from density_split import density_tables
from scipy.optimize import linprog
def trial(b,lo,hi):
    start=time.monotonic();parts=replay(b,cap=hi,return_parts=True);aa,ee=density_tables()
    for i,(p,q) in enumerate(zip(aa,ee)):
        parts[f"lower_{i}"]=[(int(w)-int(v)*lo)/28 for v,w in zip(p,q)]
        parts[f"upper_{i}"]=[(int(v)*hi-int(w))/28 for v,w in zip(p,q)]
    spec=list(parts);S=np.array([list(map(float,parts[k])) for k in spec]);norm=np.max(abs(S),axis=1);norm[norm==0]=1
    so=linprog(np.r_[np.zeros(len(S)),1.],A_ub=np.c_[S.T/norm,-np.ones(410)],b_ub=np.zeros(410),A_eq=np.r_[np.ones(len(S)),0][None,:],b_eq=[1.],bounds=[(0,None)]*len(S)+[(None,None)],method="highs")
    mu={k:F(max(0,round(v/n*10**13)),10**13) for k,v,n in zip(spec,so.x,norm) if v>0}
    cols=[sum(m*parts[k][h] for k,m in mu.items()) for h in range(410)];ceil=max(cols)
    rec=dict(beta=str(b),lo=str(lo),hi=str(hi),multipliers={k:str(v) for k,v in mu.items()},ceiling=str(ceil),decimal=float(ceil),seconds=time.monotonic()-start,columns=list(map(str,cols)))
    print(str(b),str(lo),str(hi),float(ceil),len(mu),flush=True);return rec
def go(b):
    ans=[];queue=[(8*b,F(7,25)),(F(7,25),F(29,100)),(F(29,100),F(3,10)),(F(3,10),F(31,100)),(F(31,100),F(8,25)),(F(8,25),F(1,2))]
    while queue:
        lo,hi=queue.pop(0);v=trial(b,lo,hi)
        if v["decimal"]>=0 and hi-lo>F(1,200) and F(7,25)<=lo and hi<=F(8,25):
            mid=(hi+lo)/2;queue.extend([(lo,mid),(mid,hi)])
        else:ans.append(v)
    write(f"density_salvage_{b.numerator}_{b.denominator}.json",ans)
if __name__=="__main__":
    for val in sys.argv[1:]:go(F(val))
