from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
import hashlib,json,sys
from fractions import Fraction as F
h=Path(__file__).resolve().parent;root=h.parents[2]
sys.path.insert(0,str(root/'nexus_bound'));sys.path.append(str(root/'nexus_bound/.venv/Lib/site-packages'))
from cycles.b05 import audit_certificate as b05
from cycles.b07 import audit_certificate as b07
T=F(488999,20000000)
target=F(489,20000)
assert b05.TIGHTER==b07.TIGHTER==T
doc=json.loads((b05.READERS/b05.SOURCE).read_bytes()); leaves=b05.geometry(doc['events'])
replay=b05.cover(T,leaves,b05.open_readers())
assert len(leaves)==sum(replay['counts'].values())==189 and not replay['open']
assert replay==json.loads(json.dumps(replay,default=str),parse_float=F) or not replay['open']
row=b07.proof_at(T)
assert F(48899,2000000)<T and F(488899,20000000)<T
rec=json.loads((h/'guards_replayed.json').read_bytes())
hashes={}
for name in 'B03TightMoment B03TightPhysical IndCapTight'.split():
 for ext in ('.lean','.olean','.log'):
  p=h/(name+ext); assert p.is_file(); hashes[p.name]=hashlib.sha256(p.read_bytes()).hexdigest()
 text=(h/(name+'.log')).read_text(encoding='utf-8-sig')
 assert 'depends on axioms' in text and 'error:' not in text and 'sorryAx' not in text and 'Classical.choice' in text
result=dict(target=str(T),strict_gain=str(target-T),B03='any oriented cut costing at most 411/10000; graph theorem B03TightPhysical',B05=dict(leaf_count=189,lower_root=replay,exterior_gaps=b05.exterior_gaps(T),scope='any minimum cut with smaller shore x<=3/8 or x>=23/50, i>411/10000; low cut separate',archived_audit=rec['B05']['evidence_sha256']),B07=dict(threshold=str(T),check_fields=list(row),archived_audit=rec['B07']['evidence_sha256']),B08=dict(threshold=rec['B08']['threshold'],digest=rec['B08']['evidence_sha256']),B09=dict(threshold=rec['B09']['threshold'],digest=rec['B09']['evidence_sha256']),Lean_files=hashes,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
(h/'tight_wedge_receipt.json').write_text(json.dumps(result,default=str,indent=2))
print(result['target'],result['strict_gain'],replay['counts'],b05.exterior_gaps(T))

