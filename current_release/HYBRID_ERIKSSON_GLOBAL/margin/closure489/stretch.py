from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
import hashlib,json,sys
from fractions import Fraction as F
h=Path(__file__).resolve().parent;root=h.parents[2]
sys.path.insert(0,str(root/'nexus_bound'));sys.path.append(str(root/'nexus_bound/.venv/Lib/site-packages'))
from cycles.b05 import audit_certificate as b05
from cycles.b07 import audit_certificate as b07
from cycles.b08 import audit_certificate as b08
leaves=b05.geometry(json.loads((b05.READERS/b05.SOURCE).read_bytes())['events'])
readers=b05.open_readers();out={}
for s in ('48899/2000000','48898/2000000','48897/2000000','48896/2000000','48895/2000000','48894/2000000','48890/2000000'):
 t=F(s);d=out[s]={}
 for name,fn in [('B05',lambda:b05.cover(t,leaves,readers)),('B07',lambda:b07.proof_at(t))]:
  try:d[name]=fn()
  except AssertionError as e:
   tb=e.__traceback__
   while tb.tb_next:tb=tb.tb_next
   d[name]=dict(error=tb.tb_frame.f_code.co_name,line=tb.tb_lineno)
 print(s,'b05',len(d['B05'].get('open',[])),d['B05'].get('error'),'b07',d['B07'].get('error','PASS'),d['B07'].get('line',''),flush=True)
(h/'stretch_raw.json').write_text(json.dumps(out,default=str,indent=2))

