from master import *
import inspect
from hashlib import sha256
from contextlib import redirect_stdout
import io
GRID=10**30
src=inspect.getsource(dual.verify)
assert src.count("scale=10**14")==1
env=dict(dual.__dict__)
exec(compile(src.replace("scale=10**14","scale=10**30"),"<directed-verifier-30>","exec"),env)
verify30=env["verify"]
def propose30(path,box,eps="1e-14",S="10**15"):
    src=inspect.getsource(dual.propose);rec={}
    def capture(k,v):
        if "ldl" in v:rec.update(v)
    assert src.count("den=10**12")==1 and src.count("S=10**10")==1 and src.count("1e-14*max")==1
    env=dict(dual.__dict__,save=capture,verify=verify30)
    # Floats only propose Gram factors and nonnegative row weights. The directed verifier uses integers.
    src=src.replace("den=10**12","den=10**18").replace("S=10**10","S="+S).replace("1e-14*max",eps+"*max")
    exec(compile(src,"<proposal-18>","exec"),env)
    with redirect_stdout(io.StringIO()):
        env["propose"]("hybrid_precise","any","cuts",box,path)
    return rec
def obj(name):
    fron=read(REG/"frontier.json");return [tuple(map(F,a)) for a in fron[name.split(".")[0]][name]]
def make(k):
    b=obj(k);tile=k.split("/")[0];o=tile.split(".")[0];arr=[];at=time.monotonic()
    for trunk in ("tile_"+tile,"patch_"+o):
        path=ARCH/("round3_cuts_"+trunk+"_any.npz");ref=REG/"retarget_sources"/path.with_suffix(".json").name
        if not path.exists() or not ref.exists():continue
        old=dict(read(ref),box_override=b)
        for tag,rec in [("arch",old)]+[(s,propose30(path,b,eps,S)) for s,eps,S in (("hi","1e-14","10**15"),("tight","1e-17","10**15"))]:
            v=verify30(rec,True);assert len(v)==1031
            ub=F(int(max(v)),GRID)
            name="precise_"+fname(k)+"_"+trunk+"_"+tag
            if tag!="arch":(D/(name+".json")).write_text(json.dumps(rec,default=str),encoding="utf-8")
            (D/(name+"_cols.json")).write_text(json.dumps([str(vj) for vj in v]),encoding="utf-8")
            arr.append(dict(name=name,ub=str(ub),positive=sum(x>=0 for x in v),box=b))
            if ub<0:print("CLOSED-HI",k,ub,flush=True)
    (D/("prec_"+fname(k)+"_summary.json")).write_text(json.dumps(arr,default=str),encoding="utf-8")
    print("PREC",k,[(r["name"][-9:],float(F(r["ub"])),r["positive"]) for r in arr],time.monotonic()-at,flush=True)
if __name__=="__main__":
    for key in sys.argv[1:]:make(key)

