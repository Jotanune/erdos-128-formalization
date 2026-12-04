from exchange import *
from fractions import Fraction as F
import hashlib
def exactvec(base,ex,i,s,t,p,lam):
    a,b=p;v=[a*a,a*b,b*b];r=base[i].astype(np.int64)
    cs=[-4*B*c for c in v]+[q/2 for q in v]+[lam*a,lam*b,-lam*lam]
    scale=math.lcm(*(q.denominator for q in cs));arr=np.concatenate([r,ex[i,s,t].astype(np.int64)])
    return np.array([int(y*scale) for y in cs],dtype=object)@arr,720*scale
def main():
    report=read(D/"exchange_scan.json");base,ex=decks();out={}
    with gzip.open(ARCH/"round3_features.pkl.gz","rb") as f:own=pickle.load(f)["owner"]
    for key in ("pilot1","leaf7_0"):
        data=read(ARCH/("round4_primal_"+key+"_small.json"));p=np.zeros(1031,dtype=object)
        for i,v in zip(own,data["lambda_num"]):p[i]+=int(v)
        assert sum(p)==int(data["den"])
        z=report["exact_"+key]["minimum"];i=z["index"];s=RULES.index(tuple(z["source"]));t=RULES.index(tuple(z["target"]))
        p0=tuple(map(F,z["baseline"]));h=F(z["tau"]);v,den=exactvec(base,ex,i,s,t,p0,h)
        val=F(int(v@p),den*sum(p));assert val<0
        out[key]=dict(root=ROOTS[i],donor=RULES[s],receiver=RULES[t],tau=str(h),base=list(map(str,p0)),margin=str(val),decimal=float(val))
    print(out);(D/"exact_separation.json").write_text(json.dumps(out,indent=2),encoding="utf-8")
if __name__=="__main__":main()

