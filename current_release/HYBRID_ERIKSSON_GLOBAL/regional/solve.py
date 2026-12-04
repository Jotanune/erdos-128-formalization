from catalog import *
import round4_engine as engine
import round4_layers as layers
import round3_dual as dual
from round3_xy_sdp import decode,targets,clip,g
from round3_transfer import hull
ORIG_SYS=layers.system4
ORIG_REC=layers.recipes4
ORIG_DATA=engine.data
MODE="D"
FIBER=False
def extra(box):
    rows=catalog(clip(box),MODE)
    return rows
def numerical(d,f,b,alt,reg,products):
    out,marked=ORIG_SYS(d,f,b,alt,reg,products)
    prim=primitives()
    for name,e in extra(b).items():
        mat=sum(float(v)/prim[k][1]*prim[k][0] for k,v in e.items())
        out.append((name,mat.tocsr()))
    return out,marked
def symbolic(raw,aux,b,reg,alt,products):
    rows,marked=ORIG_REC(raw,aux,b,reg,alt,products)
    return rows+[(name,Expr(e)) for name,e in extra(b).items()],marked
def data4():
    raw,aux=ORIG_DATA();raw.update(primitives());return raw,aux
layers.system4=numerical;layers.recipes4=symbolic;engine.data=data4

def domains():
    frontier=read(HERE/"frontier.json");orig=targets();cases=read(ARCH/"round4_cases.json")
    out={o:dict(box=orig[o],origin=o,members=ids,kind="original") for o,ids in ((o,sorted(z)) for o,z in frontier.items())}
    for k in ("pilot1","pilot2","pilot3","leaf7_0","leaf7_1","leaf82_0","leaf82_1"):
        cs=cases[k];out[k]=dict(cs,box=decode(cs["box"]))
    for o,arr in frontier.items():
        by=defaultdict(list)
        for key in arr:by[key.split("/")[0]].append(key)
        for t,ids in by.items():
            out["t"+t]=dict(box=hull(decode(arr[l]) for l in ids),members=sorted(ids),origin=o,kind="tile")
    return out
def one(key,reg,mode,tlim=55):
    global MODE
    MODE=mode
    assert (HERE/"gate.json").exists()
    cs=domains()[key];b=cs["box"];name=mode+"_"+key+"_"+reg
    if (HERE/(name+".json")).is_file():return read(HERE/(name+".json"))
    geo,_=g.box_params(T,F(919,2500),clip(b));assert geo["j"].hi/geo["y"].lo**2<F(1243,10000) and geo["y"].hi**2/25<T
    ctx=dict(mbranch="lo",C=None,hybrid=mode);layers.setup(ctx)
    d=engine.load();f=engine.feats()
    res,pr,ray=engine.optimize(d,f,b,True,reg,tlim,products=True,refined=True,mode="ray")
    path=HERE/(name+".npz");np.savez_compressed(path,primal=pr,dual=ray)
    cert=engine.candidate(key,reg,b,path,ctx);check=engine.verify(cert)
    if check["bound"]<0:save("cert_"+name+".json",cert)
    res.update(key=key,regime=reg,box=b,branch_m="lo",mode=mode,bound=check["bound"],exact=check["bound"]<0,
        checked_seconds=check["seconds"],types=check["types"],min_pivot=check["min_LDL_pivot"])
    save(name+".json",res);print(key,reg,mode,res["status"],check["bound"],flush=True);return res
if __name__=="__main__":
    for key in sys.argv[1].split(","):
        for reg in sys.argv[2].split(","):one(key,reg,sys.argv[3],int(sys.argv[4]) if len(sys.argv)>4 else 55)

