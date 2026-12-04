"""Join the stronger certified cheap-cut theorem to the eleven exact density certificates."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import freeze_c4 as base
from fractions import Fraction as F
import inspect
def main():
    H=base.H;tag="c5window2397"
    part=base.read(H/"c4_master"/(tag+"_partition.json"))
    assert F(part["b"])==F(2397,100000) and F(part["assumes_all_cuts_at_least"])==F(1,25)
    rich=H/"c2_physical"/"next"/"cheap_improve"/"freeze_2397.json"
    assert base.sha(rich)=="f4b6aa95c3794752ed91ad6bd4103d042bd9c293bb16b710ed81b4027a9895de"
    for name,digest in base.read(rich)["files"].items():assert base.sha(rich.parent/name)==digest
    src=inspect.getsource(base.freeze)
    src=src.replace("assert b>=F(3,125)","assert b==F(2397,100000)")
    src=src.replace("    record=dict(",'''    deps.extend(["c2_physical/next/cheap_improve/freeze_2397.json","c2_marked/verify_post240.py","c2_physical/next/cheap_improve/DiscountOperator.lean","c2_physical/next/cheap_improve/CompletedAnchor.lean"])
    record=dict(''')
    env=dict(base.freeze.__globals__);exec(compile(src,"exact_2397_delivery","exec"),env);env["freeze"](tag)
if __name__=="__main__":main()
