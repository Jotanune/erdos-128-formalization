import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,subprocess,time,hashlib,sys
sys.stdout.reconfigure(encoding="utf-8")
from pathlib import Path
D=Path(__file__).resolve().parent
S="/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/structural"
def main():
    (D/"mount").mkdir(exist_ok=True)
    # Ensure Unix terminal newlines regardless of the host editor.
    sh=D/"compile.sh";sh.write_bytes(sh.read_bytes().replace(b"\r\n",b"\n"))
    src=D/"Structural.lean"
    base=["wsl","-d","Ubuntu-24.04","-u","root","--cd",S,"--exec","/usr/bin/unshare","--mount","--propagation","private","/bin/bash",S+"/compile.sh"]
    version=subprocess.run(base+["--version"],capture_output=True,timeout=57,check=True).stdout.decode().strip()
    start=time.monotonic();z=subprocess.run(base+["-DwarningAsError=true","-o","Structural.olean","Structural.lean"],capture_output=True,timeout=57)
    elapsed=time.monotonic()-start;out=(z.stdout+z.stderr).decode(errors="replace");print(out,flush=True);assert z.returncode==0
    assert "sorryAx" not in out
    sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    receipt=dict(version=version,seconds=elapsed,source=sha(src),olean=sha(src.with_suffix(".olean")),output=out)
    (D/"lean_receipt.json").write_text(json.dumps(receipt,indent=2),encoding="utf-8")
if __name__=="__main__":main()

