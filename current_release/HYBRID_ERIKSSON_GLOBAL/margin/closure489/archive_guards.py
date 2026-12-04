from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[k]='1'
import json,sys,subprocess,hashlib
from fractions import Fraction as F
h=Path(__file__).resolve().parent;r=h.parents[2]
assert r.name=='Erdos128'
src=r/'arxiv_suite_v2/tools/colored_prior_replay.py'
freeze=r/'arxiv_suite_v2/build/colored-prior-inputs'
out={}
for num in (3,5,7,8,9):
    raw=subprocess.check_output([sys.executable,'-B',str(src),'--child',str(num)],env=dict(os.environ,PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1'),timeout=165)
    record=json.loads(raw)
    archived=json.loads((freeze/f'b{num:02}.json').read_bytes())
    for k in ('scope','threshold','external','checked_fields','evidence_sha256','reader_sha256'): assert record[k]==archived[k],k
    # Newly imported helper paths can differ. The exact expected content is pinned in the frozen archive.
    for p,d in archived['inputs_sha256'].items(): assert hashlib.sha256((r/p).read_bytes()).hexdigest()==d,p
    for p,d in record['inputs_sha256'].items(): assert hashlib.sha256((r/p).read_bytes()).hexdigest()==d,p
    out[f'B{num:02}']=record
    print(num,record['threshold'],len(record['inputs_sha256']),record['seconds'],flush=True)
(h/'guards_replayed.json').write_text(json.dumps(out,indent=2,ensure_ascii=False),encoding='utf-8')

