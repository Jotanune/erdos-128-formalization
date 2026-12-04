"""Exact replay of a C4 full-band dual, regenerating every named physical direction."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from c4_portfolio import cm,regenerate,F,ROOT,read,put
import replay_c3 as base
import inspect
def verify(tag,b,lo,hi):
    assert F(3,125)<=b<=F(61,2500)
    # The strict cheap-cut theorem also allows the endpoint b=3/125.
    if b==F(3,125):
        assert (cm.H/"margin"/"closure489"/"cheap_freeze.json").is_file()
    code=inspect.getsource(base.replay)
    code=code.replace("F(3,125)<b","F(3,125)<=b")
    first='        if k.startswith("ARMS_"):'
    assert code.count(first)==1
    code=code.replace(first,'''        if k.startswith(("LG_","RHOSOS_","FCUB_","CUB_","BAL_","RATES_")):
            j,x,d=regenerate(k,b,lo,hi);assert j==k;fresh[k]=x,d
        elif k.startswith("ARMS_"):''')
    env=dict(base.replay.__globals__,OUT=ROOT,out=lambda key,z:put(ROOT/key,z),regenerate=regenerate)
    exec(compile(code,"exact_c4_replay","exec"),env);env["replay"](tag,b,lo,hi)
if __name__=="__main__":
    import sys
    verify(sys.argv[1],*(F(z) for z in sys.argv[2:5]))
