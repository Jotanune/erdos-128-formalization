from pathlib import Path
import os,json,re,subprocess,sys,time,hashlib
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[key]="1"
sys.stdout.reconfigure(encoding="utf-8")
HERE=Path(__file__).resolve().parent
def run(module):
    assert re.fullmatch(r"[A-Za-z0-9_]+",module)
    start=time.monotonic();wd="/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/c2_global/finite_lift"
    cmd=["wsl","-d","Ubuntu-24.04","-u","root","--cd",wd,"--exec","/usr/bin/timeout","55","/usr/bin/unshare","--mount","--propagation","private","/bin/bash",wd+"/lean_stage.sh",module]
    p=subprocess.run(cmd,capture_output=True,timeout=57);txt=(p.stdout+p.stderr).decode(errors="replace");print(txt)
    (HERE/(module+".log")).write_text(txt,encoding="utf-8")
    if p.returncode:raise SystemExit(p.returncode)
    sha=lambda suffix:hashlib.sha256((HERE/(module+suffix)).read_bytes()).hexdigest()
    (HERE/(module+"_receipt.json")).write_text(json.dumps(dict(toolchain="4.21.0",seconds=time.monotonic()-start,source=sha(".lean"),object=sha(".olean"),output=txt),indent=2),encoding="utf-8")
if __name__=="__main__":run(sys.argv[1])

