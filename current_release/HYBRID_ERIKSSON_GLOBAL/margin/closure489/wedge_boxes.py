from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
from fractions import Fraction as F
import json,hashlib,collections
h=Path(__file__).resolve().parent
src=h.parents[1]/'regional/frontier.json'
doc=json.loads(src.read_bytes()); rep={}
allrows=[]
for origin,leaves in doc.items():
 rows=[]
 for key,b in leaves.items():
  (xl,xh),z,(il,ih),(ll,lh)=[tuple(map(F,a)) for a in b]
  assert 0<xl<=xh<F(1,2) and 0<=ll<=lh
  lo=il+xl*(1-xl)*ll;hi=ih+xh*(1-xh)*lh
  slope=il+F(3,20)*(lo-F(151,1000))
  flags=dict(low=lo>=F(151,1000),high=hi<=F(3197,20000),slope=slope>=F(2,47),floor=il>=F(411,10000))
  rows.append(dict(leaf=key,Pmin=str(lo),Pmax=str(hi),affine_min=str(slope),**flags))
 rep[origin]=dict(leaves=len(rows),whole_raw_box=sum(all(r[k] for k in flags) for r in rows),whole_density=sum(r['low'] and r['high'] for r in rows),whole_affine=sum(r['slope'] for r in rows))
 allrows.extend(rows)
out=dict(sha=hashlib.sha256(src.read_bytes()).hexdigest(),origins=rep,total=len(allrows),whole_raw_box=sum(x['whole_raw_box'] for x in rep.values()),whole_density=sum(x['whole_density'] for x in rep.values()),whole_affine=sum(x['whole_affine'] for x in rep.values()),rows=allrows)
(h/'raw_box_domains.json').write_text(json.dumps(out,indent=2))
print({k:v for k,v in out.items() if k not in ('origins','rows')})

