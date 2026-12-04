from common2 import *
import subprocess,hashlib
def run():
    wd="/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/c2_global";script=HERE.parent/"audit"/"lean_audit.sh"
    cmd=["wsl","-d","Ubuntu-24.04","-u","root","--cd",wd,"--exec","/usr/bin/timeout","55","/usr/bin/unshare","--mount","--propagation","private","/bin/bash",wd+"/../audit/lean_audit.sh","EdgeBudgets"]
    st=time.monotonic();z=subprocess.run(cmd,capture_output=True,timeout=57);output=(z.stdout+z.stderr).decode(errors="replace");print(output,flush=True)
    assert z.returncode==0
    sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    localout("lean_edges.json",dict(version="4.21.0",seconds=time.monotonic()-st,source=sha(HERE/"EdgeBudgets.lean"),olean=sha(HERE/"EdgeBudgets.olean"),output=output))
if __name__=="__main__":run()
