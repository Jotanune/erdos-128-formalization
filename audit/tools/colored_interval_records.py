"""Recover the signed global-wedge and local product rows, including their clipped boxes."""
from collections import Counter
import importlib.util
import json
from fractions import Fraction as F
from colored_fixed_records import BASE,sha
from colored_recipe_audit import GEN
from forest_joint_tables import rat,const

T=F(489,20000)
ALPHA=F(919,2500)
def product(left,right,scale):
    result=Counter()
    for k,v in left.items():
        for l,w in right.items():
            result["geo_"+"_".join(sorted((k,l)))]+=v*w*scale
    return {k:str(v) for k,v in result.items() if v}
def terms(t):
    return {k:str(v) for k,v in t.items() if v}

def receipt():
    linear=BASE/"build/colored-linear-recipes.json";baseline=BASE/"build/colored-scalar-records.json"
    d=json.loads(linear.read_bytes())
    assert sha(GEN)==d["geometry_sha256"]
    spec=importlib.util.spec_from_file_location("frozen_interval_geometry",GEN)
    g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
    scalar={r["certificate"]:r for r in json.loads(baseline.read_bytes())["records"]}
    records={};weights=Counter()
    for ix,(name,record) in enumerate(sorted(d["proofs"].items())):
        parent=scalar[name];b=tuple(tuple(map(F,ab)) for ab in parent["box"])
        a,reason=g.box_params(T,ALPHA,b);assert reason is None
        x,y,xy,i,j,h,L,q,t,mu,s=[a[k] for k in ("x","y","xy","i","j","h","L","q","t","mu","s")]
        il,ih,jl,jh=map(F,parent["prices"][:4]);assert (il,ih,jl,jh)==(i.lo,i.hi,j.lo,j.hi)
        assert L.lo==max(b[3][0],(2*jl/(1-b[0][0])**2)/(b[0][1]/(1-b[0][1])))
        assert L.hi==min(b[3][1],(F(3197,20000)-il)/xy.lo)
        e0=(((1-L)*(t-h*L)-h*L.sq())/q).lo
        hw=((h/q)/(y*x.sq())).lo
        c0=1/(x.hi*y.hi**2);B=(T/y.sq()).lo
        floor=max(F(0),min((mu-a["dmax"]*q).lo,((t-h*L)/q).lo))
        budget=[q.lo,q.hi,B,s.hi,mu.hi,c0,e0,hw,floor]
        constructors={}
        def add(key,t,desc):constructors[key]=(terms(t),desc)
        for k in range(5):
            tip=s.hi*F(k,10);slope=q.lo+B*s.hi/(s.hi-tip)**2;off=-B*tip**2/(s.hi-tip)**2
            add(f"H{k}",{"1":mu.hi-slope*e0-off,"mainydW":-c0,"mainyWW":-slope*hw},["wedge",k])
            add(f"H0_{k}",{"1":mu.hi-slope*floor-off,"mainydW":-c0},["wedgeFloor",k])
        add("H_cubic",{"1":F(163,500)*q.hi-e0,"mainyWW":-hw},["cubic"])
        cl,ch=xy.lo*L.lo,xy.hi*L.hi
        ranges={"x":(x.lo,x.hi),"i":(il,ih),"j":(jl,jh),"C":(cl,ch),
                "P":(max(F(151,1000),il+cl),min(F(3197,20000),ih+ch))}
        for key,(a0,a1) in ranges.items():
            add("interval_product_"+key,product({key:1,"1":-a0},{"1":a1,key:-1},1/max(a1-a0,F(1,1000))),["product",key])
        add("interval_product_L",product({"C":1,"xy":-L.lo},{"xy":L.hi,"C":-1},100),["product","L"])
        z0,z1=b[1];floorj=lambda z:{"1":z*(F(2,47)-T),"x":z/4,"xx":-z/2,"yy":(1-z)*4*T}
        left={k:-v for k,v in floorj(z0).items()};left["j"]=1
        right=floorj(z1);right["j"]=-1
        add("interval_product_z",product(left,right,1000),["product","z"])
        used={}
        for index,row in record["sides"][0].items():
            if row["name"] not in constructors:continue
            expected,desc=constructors[row["name"]]
            assert row["terms"]==expected,(name,row["name"],row["terms"],expected)
            flags={a for a,_ in row["weights"]};maxflag=6 if desc[0]=="product" else 1
            assert len(flags)==len(row["weights"]) and all(0<=a<maxflag and F(v)>0 for a,v in row["weights"])
            weights[row["name"]]+=len(flags)
            used[index]={"kind":desc,"flags":sorted(flags)}
        records[name]=dict(index=ix,archive=parent["certificate_sha256"],budget=list(map(str,budget)),used=used)
    assert all(weights[k]==d["used_row_names"][k] for k in weights)
    return dict(sources={p.name:sha(p) for p in (linear,baseline,GEN)},records=records,counts=dict(sorted(weights.items())),
                products=sum(v for k,v in weights.items() if k.startswith("interval_")),wedges=sum(v for k,v in weights.items() if k.startswith("H")))

def source(data):
    entries=[]
    for record in data["records"].values():
        entries.append(const(record["budget"]))
    return "\n".join(["import Main_ColoredWedgeParameters","import Main_ColoredArchivedPrices","namespace SparseHalfSuite.ColoredCuts",
        "def storedBudgets : List Wedge.Budget:=[",",\n".join("  "+s for s in entries)+"]",
        "theorem budgets_check : storedBudgets.length=archiveScalarPrices.length ∧",
        "    (storedBudgets.zip archiveScalarPrices).all (fun (b,r)=>b.check r)=true:=by decide +kernel",
        "end SparseHalfSuite.ColoredCuts","#print axioms SparseHalfSuite.ColoredCuts.budgets_check",""])

if __name__=="__main__":
    d=receipt()
    (BASE/"build/colored-interval-records.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    (BASE/"lean_suite/Main_ColoredStoredBudgets.lean").write_bytes(source(d).encode())
    print(d["products"],d["wedges"])
