from pathlib import Path
import os,json,sys
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as Q
import math
import gate_v13 as gate
import anchored_filters as joint_rows
from anchored_lp import price
here=Path(__file__).parent
T,I,lo,hi,il=map(Q,sys.argv[1:]);gate.x0=.4;gate.H=.5;gate.I0=.04;gate.F=lambda n,d=1:n/d;gate.upper_root=math.sqrt
def init(x,f):
    tt,ii=float(T),float(I);xx,ff=float(x),float(f);y=1-xx;k=.5-xx
    z=gate.calc(tt,ii,float(hi),xx,xx,ff,ff,il=float(il),rho_lo=float(lo))
    if z is None or z['gap']>0:return
    ph=xx*(ii+xx*k/2)-tt;mu=(ii+xx*k/2-tt-ff*ph/xx)/(y*y);r=2*mu
    s=r+(1-ff)*ph/(y*y*k);q=k/y
    return (x,f,z['gap'],(4*tt,mu,s,r,r,q,q,.373/(2*y),y/xx,.373/xx,z['L'],z['D'],z['c']))
items=[]
for xi in range(3750,4250,5):
    for fi in range(0,33):
        z=init(Q(xi,10000),Q(fi,32))
        if z:items.append(z)
items.sort(key=lambda z:z[2])
old=set(); fails=[]; bank=[];total=len(items)
cache=[]
for jf in here.glob('joint_bank_*.json'):
    cache.extend(tuple(map(Q, line)) for line in json.loads(jf.read_text())['additional_prices'])
for row in items:
    x,f,_,args=row
    cand=bank+cache+list(joint_rows.proposals(args[3]))
    if any(joint_rows.exclude(*args[:-1],*[float(v) for v in c],args[-1]) for c in cand):continue
    if len(fails)>=3 or len(bank)>=35:break
    pt=price(T,I,x,f,hi,il,nav=112)
    if pt and float(pt[3])>args[-2]:
        bank.append(pt[:3])
    else:fails.append((str(x),str(f),float(pt[3]) if pt else None,args[-2],row[2]))
out={"scope":[str(v) for v in (T,I,lo,hi,il)],"initial":total,"additional_prices":[list(map(str,k)) for k in bank],"still_open_samples":len(fails),"fail_examples":fails[:5]}
fn=here/("anchored_"+"_".join(str(v).replace("/","d") for v in (T,I,hi))+".json")
fn.write_text(json.dumps(out,indent=2));print(fn.name,total,len(bank),len(fails),fails[:2])

