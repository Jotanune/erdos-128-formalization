"""Price residual SDP directions on an unconditional outer density interval."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import c5_window as cw,inspect,sys
def main(b,l,h):
    assert 8*b<=l<h<=cw.F(1,2)
    cw.slabs.oldfetch_c4=cw.slabs.fetch;cw.slabs.fetch=cw.imported
    src=inspect.getsource(cw.solve_window)
    tok="    base=slabs.catalog(b,h)";assert src.count(tok)==1
    src=src.replace(tok,'    base={k:v for k,v in slabs.catalog(b,h).items() if k[0] not in ("mincut","cut_R")}')
    ns=dict(cw.solve_window.__globals__);exec(compile(src,"unconditional_density_window","exec"),ns)
    tag="worldDynamic_"+"_".join(str(v).replace("/","d") for v in (b,l,h))
    return ns["solve_window"](b,l,h,tag,[])
if __name__=="__main__":main(*(cw.F(x) for x in sys.argv[1:4]))
