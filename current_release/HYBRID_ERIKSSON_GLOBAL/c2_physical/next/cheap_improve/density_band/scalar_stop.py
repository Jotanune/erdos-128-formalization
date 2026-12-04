"""Exact point probes in two independently written analytical upper bounds."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json
from pathlib import Path
from fractions import Fraction as Q
import gate_v10,check_v10
from independent import iv
cases=[
    ("west","119/5000","201/5000","7/25","151/500","401/10000","3931/10000","23/40"),
    ("east-1","119/5000","1/25","151/500","49019/160000","7983/200000","1189/3000","29/40"),
    ("east-2","477/20000","1/25","49019/160000","4973/16000","7991/200000","401/1000","7/10"),
    ("east-3","477/20000","1/25","4973/16000","50441/160000","399/10000","401/1000","7/10")
]
out=[]
for name,*others in cases:
    T,I,l,h,il,x,f=map(Q,others)
    a=gate_v10.calc(T,I,h,x,x,f,f,il,l)
    b=check_v10.bounds(T,I,h,iv(x),iv(f),il,l)
    print(name, None if a is None else float(a["gap"]), None if b is None or b is False else float(b),flush=True)
    assert a and b is not None and b is not False and a['gap']<0 and b<0
    out.append(dict(region=name,T=str(T),cap=str(I),input_floor=str(il),rho=[str(l),str(h)],
        x=str(x),f=str(f),first={k:str(a[k]) for k in ['L','D','V','B','S','Imin','gap']},second_gap=str(b)))
path=Path(__file__).parent/'inconclusive_points.json'
path.write_text(json.dumps(out,indent=2))
for r in out:print(r['region'],float(Q(r['first']['gap'])),float(Q(r['second_gap'])))

