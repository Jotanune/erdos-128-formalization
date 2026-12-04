import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import subprocess,sys,time,json,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
cwd="/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/c2_physical/next/fractional"
p=D/"hc_compile.sh";p.write_bytes(p.read_bytes().replace(b"\r\n",b"\n"))
args=["wsl","-d","Ubuntu-24.04","-u","root","--cd",cwd,"--exec","/usr/bin/unshare","--mount","--propagation","private","/bin/bash",cwd+"/hc_compile.sh"]
start=time.monotonic();z=subprocess.run(args,capture_output=True,timeout=57);sys.stdout.buffer.write(z.stdout+z.stderr)
if z.returncode:sys.exit(z.returncode)
assert b"sorryAx" not in z.stdout
sha=lambda f:hashlib.sha256((D/f).read_bytes()).hexdigest()
(D/"fractional_lean_receipt.json").write_text(json.dumps(dict(toolchain="4.21.0",source=sha("FractionalArms.lean"),object=sha("FractionalArms.olean"),diagnostics=z.stdout.decode(),seconds=time.monotonic()-start),indent=2),encoding="utf-8")



