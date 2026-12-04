from pathlib import Path
import hashlib,json,os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
D=Path(__file__).parent
files=["CHEAP_IMPROVED.md","certify.py","independent.py","physical_controls.py","frontier.py","projected_obstructions.json","physical_controls.json","bound_2397d100000.json","independent_2397d100000.json"]
out=dict(threshold="2397/100000",discount="3/100000",method="mathematical proof, independent rational interval arithmetic, direct physical controls",files={k:hashlib.sha256((D/k).read_bytes()).hexdigest() for k in files})
p=D/"freeze_2397.json"
if p.exists():assert out==json.loads(p.read_bytes()),"Frozen bytes changed"
else:p.write_text(json.dumps(out,indent=2),encoding="utf-8")
print(hashlib.sha256(p.read_bytes()).hexdigest())

