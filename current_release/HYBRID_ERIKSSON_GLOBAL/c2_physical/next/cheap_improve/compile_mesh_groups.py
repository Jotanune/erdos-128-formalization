"""Compile a consecutive slice of proof modules serially; per-module wall clock remains 57s."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import time,json,sys,hashlib,subprocess
from pathlib import Path
here=Path(__file__).parent.resolve()
mods=json.loads((here/"mesh_modules.json").read_text())
a=int(sys.argv[1]);b=int(sys.argv[2]);tick=time.monotonic()
for mod in mods[a:b]:
    rec=here/(mod+"_receipt.json")
    if rec.exists():
        p=json.loads(rec.read_text())
        if hashlib.sha256((here/(mod+".lean")).read_bytes()).hexdigest()==p["source"] and (here/(mod+".olean")).is_file():continue
    print("starting",mod,flush=True)
    job=subprocess.run([sys.executable,"-B",str(here/"compile.py"),mod],capture_output=True,timeout=60)
    if job.returncode:
        (here/"mesh_compile_error.log").write_bytes(job.stdout+job.stderr);print("failed",mod,flush=True);sys.exit(job.returncode)
    print("ready",mod,round(time.monotonic()-tick,2),flush=True)

