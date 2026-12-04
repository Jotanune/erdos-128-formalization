from verified_columns import *
import ast
def originals():
    # The independent computation takes place in verified_columns; these imports allow a separate pointwise comparison.
    sys.path.insert(0,str(D.parent));import library,balanced,cubic
    from fractional_cubic_api import row as frow
    raw=ast.parse((H/"c2_marked"/"fractional.py").read_text(encoding="utf-8-sig"))
    chosen=[node for node in raw.body if isinstance(node,ast.FunctionDef) and node.name in ("vector","primitives")]
    env={"np":np,"math":math,"arm":library};exec(compile(ast.Module(chosen,type_ignores=[]),"original_fractional.py","exec"),env)
    def get(n,b,l,h):
        fam=n.split("_",1)[0]
        if fam=="FCUB":return frow(n,b,l,h)[1:]
        if fam=="CUB":return cubic.regenerate_cub(n,b,l/2,h/2)[1:]
        if fam=="BAL":return balanced.regenerate_bal(n,b,l/2,h/2)[1:]
        if fam=="ARMS":return library.regenerate(n,b,h/2)[1:]
        assert fam=="RATES"
        _,t,typ,ell,a,k,d,v=n.split("_");t,typ,a,k,d=map(int,(t,typ,a,k,d));vs=list(map(int,v.split(",")))
        c=balanced.coeff_bal(b,F(ell),a,k,l/2,h/2) if t==5 else library.coeff(t,b,F(ell),a,k,h/2)
        return env["vector"](library.tables()[t,typ],c,vs,d)
    return get
def go(p):
    start=time.monotonic();partbytes=p.read_bytes();z=json.loads(partbytes);get=originals();fams=("ARMS","BAL","CUB","FCUB","RATES");allrows=[]
    for tag,ll,hh,cap in z["accepted"]:
        f=p.parent/(tag+".json");j=json.loads(f.read_bytes());b,l,h=map(F,(j["b"],ll,hh))
        assert F(j["lo"])==l and F(j["hi"])==h
        sub=[F(0)]*410;rows=[]
        for lab,w in j["active_rows"]:
            if len(lab)!=1 or lab[0].split("_",1)[0] not in fams:continue
            n=lab[0];row=verified_column(n,b,l,h);v,d=get(n,b,l,h);assert row==[F(int(t),d) for t in v],n
            w=F(w);assert w>=0
            sub=[x+w*y for x,y in zip(sub,row)]
            rows.append(dict(label=n,weight=str(w),sha256=hashlib.sha256("\n".join(map(str,row)).encode()).hexdigest()))
        allrows.append(dict(leaf=tag,file_sha=hashlib.sha256(f.read_bytes()).hexdigest(),lo=ll,hi=hh,active=rows,contribution=list(map(str,sub)),max_residual="0",compared=410*len(rows)))
    res=dict(threshold=z["b"],root_receipt_sha256=hashlib.sha256(partbytes).hexdigest(),pending_count=len(z.get("left",[]))+len(z.get("open",[])),accepted_leaves=allrows,compared=sum(r["compared"] for r in allrows),seconds=time.monotonic()-start)
    (D/(p.stem+"_five_families.json")).write_text(json.dumps(res,indent=2),encoding="utf-8")
    print(p.stem,[(r["leaf"],len(r["active"])) for r in allrows],res["compared"],res["seconds"])
if __name__=="__main__":go(Path(sys.argv[1]))


