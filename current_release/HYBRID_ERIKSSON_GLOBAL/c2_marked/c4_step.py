"""Resume constraint generation with a replayable bank of localized and fractional directions."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import c4_master as cm
import sys
sys.path.insert(0,str(cm.H/"c2_physical"/"next"/"fractional"))
import fractional_cubic_api as fc
from fractions import Fraction as F
import shutil
def expand(tag,b,l,h,limit):
    bank0=cm.balanced_safe.bank
    sep0=cm.balanced_safe.separate
    for p in list(cm.OUT.glob("c4*_dual.json")):
        if p.name.startswith(tag+"_"):continue
        dst=cm.OUT/("c3_seed_"+p.name)
        if not dst.exists() or dst.read_bytes()!=p.read_bytes():shutil.copyfile(p,dst)
    def bank(b,l,h):
        yield from bank0(b,l,h);yield from fc.bank(b,l,h)
        visited=set()
        for p in cm.OUT.glob("c3_seed*_dual.json"):
            for z in cm.read(p):
                s=z["family"]
                if s in visited:continue
                visited.add(s)
                if s.startswith("LG_"):
                    _,n,t,ti,label,ws=s.split("_")
                    yield cm.localrow((int(n),int(t),int(ti),label),tuple(map(int,ws.split(","))),l,h)
                elif s.startswith("FCUB_"):
                    try:yield fc.row(s,b,l,h)
                    except ValueError:pass
    def sep(p,b,l,h,s):
        yield from sep0(p,b,l,h,s);yield from fc.pricing(p,b,l,h,30,s)
    cm.balanced_safe.bank=bank;cm.balanced_safe.separate=sep
    cm.main(tag,b,l,h,limit)
if __name__=="__main__":expand(sys.argv[1],*(F(z) for z in sys.argv[2:5]),int(sys.argv[5]))
