"""Replay local modules in topological order from the frozen source manifest."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,subprocess,sys,hashlib,time
from pathlib import Path
here=Path(__file__).parent.resolve()
z=json.loads((here/"cheap_formal_freeze.json").read_text())
s=z["sources"];seen=set()
def run(mod):
    if mod in seen:return
    seen.add(mod)
    for dep in s[mod]["imports"]:
        if dep in s:run(dep)
    assert hashlib.sha256((here/(mod+".lean")).read_bytes()).hexdigest()==s[mod]["source"]
    out=subprocess.run([sys.executable,"-B",str(here/"compile.py"),mod],capture_output=True,timeout=60)
    if out.returncode:
        sys.stdout.buffer.write(out.stdout+out.stderr);sys.exit(out.returncode)
    assert hashlib.sha256((here/(mod+".olean")).read_bytes()).hexdigest()==s[mod]["object"]
    print(len(seen),mod,flush=True)
run("CheapDiscountEndpoint")

