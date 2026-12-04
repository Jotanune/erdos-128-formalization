from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from fractions import Fraction as Q
import gate_v10 as base
from variance_dual import price_var
for raw in [('119/5000','1/25','151/500','49019/160000','7983/200000','1189/3000','29/40'),
    ('119/5000','201/5000','7/25','151/500','401/10000','3931/10000','23/40'),
    ('477/20000','1/25','49019/160000','4973/16000','7991/200000','401/1000','7/10'),
    ('19/800','1/25','7/25','151/500','399/10000','3928/10000','21/40')]:
    T,I,lo,hi,il,x,f=map(Q,raw)
    prior=base.calc(T,I,hi,x,x,f,f,il=il,rho_lo=lo)
    if prior is None:continue
    opt=price_var(T,I,x,f,hi,il,prior["D"])
    if opt:
        print(raw,float(prior["D"]),float(prior["V"]),[float(v) for v in opt],flush=True)
    else:print(raw,"unpriced",flush=True)

