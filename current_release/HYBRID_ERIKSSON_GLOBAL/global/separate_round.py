from global_sdp import *
from scipy.optimize import linprog
import warnings
warnings.filterwarnings("ignore",message="Unrecognized options detected")
def moment6(k,b):
    rec=json.loads((D.parent/"structural"/"moment6.json").read_text())
    X=np.array(rec["n8raw"],dtype=np.int64)
    c=[-4*b+4*F(125,144)*k*k,F(1,2),-1,-8*F(125,144)*k]
    den=math.lcm(*(F(z).denominator for z in c));return X@np.array([int(z*den) for z in c],dtype=np.int64),den*rec["n8den"]
def adaptive(cfg):
    name=f"{cfg}_489_20000";w=np.load(D/(name+".npz"))["primal"];aa,ee=density_tables()
    cand=scan(w,T,regional=True);seven=scan7(w);b=T;other=[]
    for tag,found,fn in (("buy",cand,lambda r:vector(r,b)),("ind7",seven,vector7)):
        for r in found:
            v,den=fn(r);s=float(w@v)/den
            if s< -1e-10:other.append((tag,r,s))
    a=rd("archival_columns.json")
    print("extra",len(other),"archival mean",float(w@np.array([float(F(v)) for v in a["cap_target"]["columns"]])),flush=True)
    write(name+"_separation.json",dict(extra=other,min_centered=cand[0],max_independent=seven[0],density_conditioned=[None if p==0 else float(q/p) for p,q in zip(aa@w,ee@w)]))
    return [(("alloc" if tag=="buy" else "ind"),r) for tag,r,sl in other]
if __name__=="__main__":
    for cfg in sys.argv[1:]:adaptive(cfg)
