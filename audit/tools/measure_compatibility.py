"""Load the verified historical modules alongside Fubini using the private Lean environment."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

SUITE = Path(__file__).resolve().parents[1]
LEAN = SUITE / "lean_suite"
sys.path.insert(0,str(LEAN))
from serial_slot import lean_slot
SP = SUITE.parent / "agent_spectral_martingale/lean"
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def main():
    work = SUITE / "build/measure_env"
    overlay = read(work / "overlay.json")
    assert sha(work / "measure_library.sqfs") == overlay["image_sha256"]
    smoke = read(LEAN / "receipts/Rigidity_Fubini.json")
    assert smoke["source"] == sha(LEAN / "Rigidity_Fubini.lean")
    census = read(SUITE / "build/source-census.json")["lean"]
    assert len(census) == 94
    linux = "/mnt/" + LEAN.drive[0].lower() + LEAN.as_posix()[2:]
    results = []
    for start in range(0, len(census), 16):
        names = sorted(census)[start:start+16]
        for name in names:
            assert sha(SP / (name + ".olean")) == census[name]["olean"]
            assert sha(SP / (name + ".lean")) == census[name]["source"]
        source = "".join(f"import {name}\n" for name in ["Rigidity_Fubini","Rigidity_SeparatedRows", *overlay["roots"], *names])
        source += "#print axioms SparseHalfSuite.Graphon.zero_sections\n"
        with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=LEAN/".tmp",
                                         delete=False, encoding="utf-8") as file:
            file.write(source)
        path = Path(file.name)
        try:
            with lean_slot():
                before = time.perf_counter()
                run = subprocess.run(["wsl", "-d", "Ubuntu-24.04", "--user", "root", "--cd", linux,
                "--exec","/usr/bin/timeout","-k","0.1","59","unshare","--mount","--propagation","private",
                "bash","compile_private.sh",".tmp/"+path.name], capture_output=True, timeout=60, encoding="utf-8")
                elapsed = time.perf_counter()-before
            output = run.stdout + run.stderr
            if run.returncode or "depends on axioms" not in output or "warning:" in output:
                raise RuntimeError(output)
            results.append({"historical":names, "elapsed_seconds":elapsed,
                            "probe_sha256":sha(path), "output":output})
        finally:
            path.unlink()
    record = dict(overlay, version=smoke["version"], smoke_receipt_sha256=sha(LEAN/"receipts/Rigidity_Fubini.json"),
                  historical_module_count=len(census), threads=1, timeout_seconds=60, probes=results)
    (SUITE/"build/measure_environment.json").write_text(json.dumps(record,indent=2)+"\n", encoding="utf-8")
    print(f"{len(census)} historical modules imported in {len(results)} batches")

if __name__ == "__main__":
    main()

