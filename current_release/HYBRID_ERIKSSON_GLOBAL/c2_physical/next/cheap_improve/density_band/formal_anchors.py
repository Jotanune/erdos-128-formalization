from pathlib import Path
import os,subprocess,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
base=Path(__file__).parent.parent
for m in ("AnchoredCoverageCap","AnchoredCoverageBothSides","JointVariancePrice"):
    try:r=subprocess.run([sys.executable,"-B","compile.py",m],cwd=base,capture_output=True,timeout=60)
    except subprocess.TimeoutExpired:print("timeout",m,flush=True);continue
    print(m,r.returncode,flush=True)
    (base/"density_band"/(m+"_lean.log")).write_bytes(r.stdout+r.stderr)

