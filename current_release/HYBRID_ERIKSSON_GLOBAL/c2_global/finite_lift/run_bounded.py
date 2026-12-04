from pathlib import Path
import os,subprocess,sys
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
P=Path(__file__).resolve().parent
def run(file,seconds,args=()):
    if file not in ("gram_family.py","coverage_jobs.py","run_modules.py","assemble_coverage.py"):raise ValueError(file)
    z=subprocess.run([sys.executable,"-B","-u",str(P/file),*args],timeout=seconds,cwd=P,check=True)
if __name__=="__main__":run(sys.argv[1],int(sys.argv[2]),sys.argv[3:])

