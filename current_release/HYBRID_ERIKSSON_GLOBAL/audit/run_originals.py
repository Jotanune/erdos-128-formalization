import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
import sys, subprocess, json, time, hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
os.environ.update(TEMP=str(base),TMP=str(base),PYTHONDONTWRITEBYTECODE="1",PYTHONIOENCODING="utf-8",PYTHONUTF8="1",PYTHONPATH=str(base/"pydeps"))
try: import networkx
except ImportError:
    if not (base/"pydeps"/"networkx").exists():subprocess.run([sys.executable,"-B","-m","pip","install","--target",str(base/"pydeps"),"--no-compile","--no-deps","networkx==3.5"],check=True,timeout=160)
state={}
for case,kind in [("second","zero_float"),("first","zero_float"),("second","cross_and_graphons"),("first","cross_and_graphons")]:
    p=base.parent/"sources"/case/"verify"/f"verify_{kind}.py"
    key=f"{case}_{kind}"
    start=time.monotonic()
    with (base/(key+".log")).open("wb") as file:
        try: rc=subprocess.run([sys.executable,"-B","-u",str(p)],cwd=base,stdout=file,stderr=subprocess.STDOUT,timeout=2600).returncode
        except subprocess.TimeoutExpired:rc=124
    state[key]=dict(exit_code=rc,seconds=round(time.monotonic()-start,3),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),log_sha256=hashlib.sha256((base/(key+".log")).read_bytes()).hexdigest())
    (base/"original_runs.json").write_text(json.dumps(state,indent=2))
    print(key,state[key],flush=True)

