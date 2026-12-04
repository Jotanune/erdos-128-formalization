from probe import *
import library_bootstrap as libboot
import halfcut
from datetime import datetime

def run(tag,b,lo,hi):
    ef.T=b;hc.T=b
    def initial(l,h):
        ee=table();gr=loadp("gram.pkl.gz")
        yield from obs(l,h)
        yield from libboot.arms.bank(b,h/2)
        previous=[OUT/"global488_dual.json"]+list(OUT.glob("c3*_dual.json"))
        for path in previous:
            for z in json.loads(path.read_bytes()):
                k=z["family"]
                if k.startswith("HC_"):
                    _,ti,ell,sg=k.split("_");yield next(hc.cut_vectors([(0,(int(ti),ell,sg))],h,ee))
                elif k.startswith("cut_") and "," not in k:
                    _,ti,sg=k.split("_");ti=int(ti);e=ee[ti];t=np.asarray(gr[6,ti].sum(axis=1)).ravel()
                    yield cut(ti,sg,e,t,e.sum(axis=1))
                elif k.startswith("ARMS_"):yield libboot.arms.regenerate(k,b,h/2)
    def dynamic(p,seed):
        for k,_,_ in libboot.arms.separate(p,b,65,seed):yield libboot.arms.regenerate(k,b,hi/2)

    code=inspect.getsource(engine.trial).replace('    from local_extra import extra_rows\n    for k,v,d in extra_rows(lo,hi):add(k,v,d)','')
    code=code.replace('HERE/(tag+"_catalog.pkl.gz")','OUT/(tag+"_catalog.pkl.gz")').replace('HERE/(tag+"_primal.npz")','OUT/(tag+"_primal.npz")')
    code=code.replace('for previous in ("upper","full","fullH"):', 'for previous in ["upper","full","fullH"] + list(previous_extras):')
    code=code.replace('path=HERE/(previous+"_dual.json")','path=(OUT if previous in previous_extras else HERE)/(previous+"_dual.json")')
    code=code.replace('if upp< -1e-8 or it==its-1:', 'if True:')
    code=code.replace('primal=p);break','primal=p)\n            if upp< -2e-10 or it==its-1 or time.monotonic()-start>460: break')
    code=code.replace('        for z in scan(p,100+it,24):','        if it%2==0:\n            for k,v,d in dynamic(p,3041+it):add(k,v,d)\n        for z in scan(p,100+it,24):')
    code=code.replace("time.monotonic()-start>460", "time.monotonic()-start>"+str(int(os.environ.get("C3_BUDGET","460"))))
    prev={"global488"}|{z.stem[:-5] for z in OUT.glob("c3*_dual.json")};prev.discard(tag)
    scope=dict(engine.trial.__globals__,OUT=OUT,localout=out,T=b,rules=legal_rule,observations=initial,cutrow=cut,prior=SimpleNamespace(build=build),dynamic=dynamic,previous_extras=prev)
    exec(compile(code,"worldwide_c3","exec"),scope)
    scope["trial"](tag,lo,hi,32)
if __name__=="__main__":run(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]))

