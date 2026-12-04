from pathlib import Path
import math,os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from fractions import Fraction as Q
import gate_v10 as base
from variance_dual import price_var
p=Path(__file__).parent
probes=[
('119/5000','1/25','151/500','49019/160000','7983/200000',[(3975,9,16),(3970,9,16),(3963,29,40),(3980,21,32),(3950,18,32),(3980,1,2),(3990,17,32),(3950,21,32)]),
('119/5000','201/5000','7/25','151/500','4013/100000',[(3931,23,40),(3930,1,2),(3940,3,5),(3950,7,10),(3920,2,5),(3910,1,2)]),
('477/20000','1/25','49019/160000','4973/16000','7991/200000',[(4010,7,10),(4000,5,8),(4020,3,4),(3980,11,20)]),
('19/800','1/25','7/25','151/500','399/10000',[(3928,21,40),(3900,2,5),(3950,5,8)]),
]
bank=[]
for *scope,qty in probes:
    T,I,lo,hi,il=map(Q,scope)
    for xa,n,d in qty:
        x=Q(xa,10000);f=Q(n,d)
        v=base.calc(T,I,hi,x,x,f,f,il=il,rho_lo=lo)
        if v is None or v['gap']>0:continue
        row=price_var(T,I,x,f,hi,il,v['D'],nav=120)
        if row:
            bank.append(dict(scope=scope,x=str(x),f=str(f),dual=list(map(str,row[:4])),Vupper=str(row[4]),oldV=str(v['V'])))
            print(x,f,float(row[4]),float(v['V']),flush=True)
(p/"variance_price_bank.json").write_text(json.dumps(bank,indent=2))

