from c3_bal import *
import os,cubic
from library_bootstrap import physical
assert Path(cubic.__file__).resolve()==physical/"cubic.py"
def optimize(tag,b,lo,hi):
    basebank=balanced_safe.bank;basesep=balanced_safe.separate
    def bank(b,l,h):
        yield from basebank(b,l,h)
        labels={r["label"] for path in physical.glob("*_cubic.json") for r in json.loads(path.read_bytes())}
        labels|={r["family"] for path in OUT.glob("c3*_dual.json") for r in json.loads(path.read_bytes()) if r["family"].startswith("CUB_")}
        for label in sorted(labels):
            try:yield cubic.regenerate_cub(label,b,l/2,h/2)
            except ValueError:pass
    def sep(p,b,l,h,s):
        yield from basesep(p,b,l,h,s)
        yield from cubic.separate_cub(p,b,l/2,h/2)
    balanced_safe.bank=bank;balanced_safe.separate=sep
    run_bal(tag,b,lo,hi)
if __name__=="__main__":
    os.environ["C3_BUDGET"]="250"
    optimize(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]))

