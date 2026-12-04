from pathlib import Path
import os,json,hashlib,time,sys,subprocess
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
D=Path(__file__).parent.resolve();mod=sys.argv[1]
assert mod.isidentifier() and (D/(mod+".lean")).is_file()
p=D/"compile.sh";p.write_bytes(p.read_bytes().replace(b"\r\n",b"\n"))
cwd="/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/c2_physical/next/cheap_improve"
cmd=["wsl","-d","Ubuntu-24.04","-u","root","--cd",cwd,"--exec","/usr/bin/unshare","--mount","--propagation","private","/bin/bash",cwd+"/compile.sh",mod]
start=time.monotonic();z=subprocess.run(cmd,capture_output=True,timeout=57);sys.stdout.buffer.write(z.stdout+z.stderr)
if z.returncode:sys.exit(z.returncode)
assert b"sorryAx" not in z.stdout and b"error:" not in z.stdout
sha=lambda f:hashlib.sha256((D/f).read_bytes()).hexdigest()
(D/(mod+"_receipt.json")).write_text(json.dumps(dict(toolchain="4.21.0",source=sha(mod+".lean"),object=sha(mod+".olean"),diagnostics=z.stdout.decode(),seconds=time.monotonic()-start),indent=2),encoding="utf-8")

