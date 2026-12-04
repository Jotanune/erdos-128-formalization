from probe import *
import replay488 as earlier
import export_sos
import library_bootstrap as libboot
import hashlib

def replay(tag,b,lo,hi):
    assert F(3,125)<b<=F(61,2500) and LO<=lo<=hi<=HI
    ef.T=b;hc.T=b;earlier.B=b
    rows=json.loads((OUT/(tag+"_dual.json")).read_bytes())
    ee=table();gr=loadp("gram.pkl.gz");primitives=np.load(BASE/"edge_flags.npz")["K"]
    fresh={k:(x,d) for k,x,d in obs(lo,hi)};recipes=legal_rule();checked=set()
    for r in rows:
        k=r["family"];co=list(map(F,r["coeff"]));assert F(r["weight"])>=0
        if k.startswith("ARMS_"):
            j,x,d=libboot.arms.regenerate(k,b,hi/2);assert j==k;fresh[k]=(x,d)
        elif k.startswith("HC_"):
            _,h,la,sg=k.split("_");assert F(la)>0 and set(sg)<=set("+-")
            j,x,d=next(hc.cut_vectors([(0,(int(h),la,sg))],hi,ee));assert j==k
            fresh[k]=(x,d)
        elif k.startswith("cut_") and "," not in k:
            _,h,sg=k.split("_");h=int(h);assert len(sg)**2==ee[h].shape[1]
            j,x,d=cut(h,sg,ee[h],np.asarray(gr[6,h].sum(axis=1)).ravel(),ee[h].sum(axis=1))
            assert j==k;fresh[k]=(x,d)
        elif "," in k:
            key,s=k.rsplit("_",1);v=np.array([int(t) for t in s.split(",")],dtype=object)
            assert len(v)==10 and key in recipes
            coef=recipes[key];d=math.lcm(*(F(z).denominator for z in coef));vals=(primitives@np.array([int(z*d) for z in coef],dtype=np.int64)).astype(object)
            fresh[k]=(vals@(v[:,None]*v[None,:]).ravel(),40320*d)
        if k in fresh:
            assert r["kind"]=="L" and r["index"]==0 and co==[1] and r["den"]==fresh[k][1]
        else:
            assert r["den"]==(56 if k=="lower_density" else 40320)
            t=(k,tuple(co),r["kind"])
            if t not in checked:assert earlier.physical_coeffs(k,co,r["kind"]),t;checked.add(t)
        if r["kind"]=="L":assert r["index"]>=0
    f=export_sos.evaluate; scope=dict(f.__globals__,loadp=lambda name:(None,None,fresh));exec(inspect.getsource(f),scope)
    v=scope["evaluate"](rows,"worldwide")
    sha=hashlib.sha256((OUT/(tag+"_dual.json")).read_bytes()).hexdigest()
    result={"threshold":str(b),"density":[str(lo),str(hi)],"minimum_cut_cost":str(F(1,25)),"active_rules":len(rows),"twoarm_active":sum(r["family"].startswith("ARMS_") for r in rows),"induced_types":len(v),"nonnegative":sum(x>=0 for x in v),"maximum":str(max(v)),"display":float(max(v)),"argmax":v.index(max(v)),"ceilings":list(map(str,v)),"dual_sha256":sha}
    out(tag+"_receipt.json",result);print(result["display"],result["argmax"],result["nonnegative"],result["twoarm_active"])
if __name__=="__main__":replay(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]))

