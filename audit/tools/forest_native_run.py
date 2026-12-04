"""Run one private Lean job with the suite's global single-worker lock."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parents[1]
OUT = BASE / "build/joint-native"
sys.path.insert(0,str(BASE/"lean_suite"))
from serial_slot import lean_slot

def run(name, args, timeout=59, *, dependency=False, independent=False):
    for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
        os.environ[key]="1"
    rel = "/mnt/" + OUT.drive[0].lower() + OUT.as_posix()[2:]
    base = ["wsl","-d","Ubuntu-24.04","--user","root","--cd",rel,"--exec","/usr/bin/timeout","-k","0.1",
            str(timeout),"/usr/bin/unshare","--mount","--propagation","private","/bin/bash","./lean_native.sh"]
    # Only independently materialized, uniquely named numerical cohorts use the
    # second lane. The standard queue continues to serialize shared dependencies.
    from forest_numeric_resources import host_window
    from contextlib import ExitStack
    with ExitStack() as locks:
        separate=False
        if independent:
            locks.enter_context(lean_slot(numeric=True))
            separate=host_window()
        if separate:
            k=base.index("--exec")+1
            base[k:k]=["/usr/bin/nice","-n","19","/usr/bin/taskset","-c","14"]
        else:
            locks.enter_context(lean_slot(dependency=dependency))
        start=time.perf_counter()
        try:
            proc=subprocess.run(base + args,timeout=60,capture_output=True,encoding="utf-8",errors="replace")
            code=proc.returncode
            text=proc.stdout+proc.stderr
        except subprocess.TimeoutExpired as e:
            code=124
            def decode(value):
                return value.decode("utf-8",errors="replace") if isinstance(value,bytes) else value or ""
            text=decode(e.stdout)+decode(e.stderr)+"\n60 s external timeout"
        elapsed=time.perf_counter()-start
    result=dict(name=name,command=base+args,seconds=elapsed,returncode=code,
                threads=1,timeout=timeout,output=text)
    if args and args[-1].endswith(".lean") and (OUT/args[-1]).is_file():
        result["source_sha256"] = sha256((OUT/args[-1]).read_bytes()).hexdigest()
    if code == 0 and "-o" in args:
        output = OUT/args[args.index("-o") + 1]
        result["object_sha256"] = sha256(output.read_bytes()).hexdigest()
    (OUT/(name+".log.json")).write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(f"{name}: {elapsed:.3f}s, code {code}",text,flush=True)
    return result

if __name__=="__main__":
    sys.exit(run(sys.argv[1],sys.argv[2:])["returncode"])
