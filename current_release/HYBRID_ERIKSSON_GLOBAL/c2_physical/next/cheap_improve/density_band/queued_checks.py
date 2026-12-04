from pathlib import Path
import os,subprocess,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
base=Path(__file__).parent.parent
batch=[("density_band/scalar_stop.py",),("density_band/control_sites_v9.py",)]+[("compile.py",m) for m in ("ExtendedCheapGuard","DensityBandVariance","DensityBandCap","DensityBias","TiltedCheapMoment","DiscountChargeCap")]
for job in batch:
    try:p=subprocess.run([sys.executable,"-B",*job],cwd=base,capture_output=True,timeout=160 if not job[0].endswith("compile.py") else 60)
    except subprocess.TimeoutExpired:
        print("timeout",job,flush=True);continue
    print(job,p.returncode,flush=True)
    (base/"density_band"/(Path(job[-1]).stem+"_scan.log")).write_bytes(p.stdout+p.stderr)

