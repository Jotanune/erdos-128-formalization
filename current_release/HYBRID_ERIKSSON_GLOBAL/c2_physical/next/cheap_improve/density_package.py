"""Replay each target serially by two interval implementations; round-off never used."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as F
import sys,json,time
from pathlib import Path
import density_gate as g,density_check as h
T,I,hi=map(F,sys.argv[1:4]);il=F(sys.argv[4]) if len(sys.argv)>4 else F(0)
assert il<I
_,w,b=g.init_floor(T,I,hi,n=18000)
assert not b,b[:1]
counts,min1,b1=g.walk(T,I,hi,maxdepth=23,il=il);print("first",counts, min1 is not None and float(min1),len(b1),flush=True)
if b1:sys.exit(1)
v=h.replay(T,I,hi,il=il);print("second",v["verified"],float(F(v["minimum"])),flush=True)
p={"T":str(T),"rho_max":str(hi),"cut_lower":str(il),"cut_upper":str(I),"first":{"preliminary_max":str(w),"counts":counts,"margin":str(min1)},"second":v}
(Path(__file__).parent/("paired_"+"_".join(str(x).replace("/","d") for x in [T,I,hi,il])+".json")).write_text(json.dumps(p,indent=2))

