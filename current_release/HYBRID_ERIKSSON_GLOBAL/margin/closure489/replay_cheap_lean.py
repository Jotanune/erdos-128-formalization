import os
os.environ.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

# Rebuild in a new directory so an old local .olean cannot satisfy a new import.
LOCAL = Path(__file__).resolve().parent
REPO = LOCAL.parents[2]
MODULES = ("TwoRootCut", "CheapMomentStability", "CheapPhysicalMoment", "CheapArithmetic",
           "RootMean", "RootConcentration", "RootGeometry", "RootTrace", "RootBias",
           "RootPurchase", "RootAdjacencyTrace", "RootCross", "RootInteriors", "RootCutIdentity",
           "PhysicalCheapSites", "CheapEndpoint", "GlobalDensityBridge", "PrintedBCL", "CheapPrintedBridge")
STATEMENT = "SparseHalfSuite.Cuts.cheap_cut_below"
TAIL = "SparseHalfSuite.Cuts.GlobalDensityBridge.printed_cheap_necessary"
BASE = "32af15ea9dfb775392ebd4f8ab16c2ef32df571e529c42d5359c958479d039b9"

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    frozen = LOCAL / "cheap_freeze.json"
    assert sha(frozen) == BASE
    vintage = json.loads(frozen.read_text("utf8"))
    for name, value in vintage["files"].items():
        assert sha(LOCAL / name) == value, name
    collecting = len(sys.argv) == 3 and sys.argv[1] == "--collect"
    target = (LOCAL / sys.argv[2]).resolve() if collecting else LOCAL / ("endpoint_replay_" + str(time.time_ns()))
    assert target.parent == LOCAL and target.name.startswith("endpoint_replay_")
    target.mkdir(exist_ok=collecting)
    drive = target.drive[0].lower()
    unix = "/mnt/" + drive + "/" + target.as_posix().split(":/", 1)[1]
    repo = "/mnt/" + drive + "/" + REPO.as_posix().split(":/", 1)[1]
    for name in MODULES:
        if collecting:
            assert sha(target / (name + ".lean")) == sha(LOCAL / (name + ".lean"))
        else:
            shutil.copyfile(LOCAL / (name + ".lean"), target / (name + ".lean"))
    lines = [
        "#!/bin/bash", "set -eu", "export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1",
        "ulimit -c 0", "mkdir ro tmp", f"repo='{repo}'",
        'mount --no-mtab -t squashfs -o loop,ro "$repo/agent_spectral_martingale/r3_cache/r3_library.sqfs" ro',
        'export LEAN_PATH="$PWD:$PWD/ro:$repo/arxiv_suite_v2/lean_suite:$repo/arxiv_suite_v2/build/scientific-freeze/verified-extraction-15340/replay-work-final-lean/objects"',
        'export TMPDIR="$PWD/tmp" LEAN_SYSROOT="$repo/nexus_bound/.toolchains/lean-4.21.0-linux"',
        'export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean"', '"$LEAN_SYSROOT/bin/lean" --version > version.txt',
        'for mod in ' + ' '.join(MODULES) + '; do',
        '  a=$(date +%s%N)',
        '  timeout -k 1 57 "$LEAN_SYSROOT/bin/lean" -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1',
        '  b=$(date +%s%N); echo "$mod $((b-a))" >> timings.txt', 'done'
    ]
    script = target / "build.sh"
    spec = ("\n".join(lines)+"\n").encode()
    if collecting:
        assert script.read_bytes() == spec
    else:
        script.write_bytes(spec)
    cmd=["wsl","-d","Ubuntu-24.04","--user","root","--cd",unix,"--exec","/usr/bin/timeout","-k","2","580",
         "/usr/bin/unshare","--mount","--propagation","private","/bin/bash","build.sh"]
    cp = subprocess.CompletedProcess(cmd, 0) if collecting else subprocess.run(cmd, check=False, capture_output=True, timeout=590)
    if cp.returncode:
        print("Build failed in", target, cp.returncode)
        print(cp.stderr.decode(errors="replace")[-1400:])
        for name in MODULES:
            logfile=target/(name+".log")
            if logfile.exists() and "error:" in logfile.read_text("utf8"):
                print(logfile.read_text("utf8")[:1800])
        return 1
    timings = dict(line.split() for line in (target/"timings.txt").read_text().splitlines())
    version = (target/"version.txt").read_text().strip()
    assert "version 4.21.0" in version
    allowed = {"propext","Classical.choice","Quot.sound"}
    assert len(timings) == len(MODULES) and all(0 < int(t) < 57_000_000_000 for t in timings.values())
    for m in MODULES:
        src=(target/(m+".lean")).read_text("utf8")
        assert not re.search(r"\b(?:sorry|admit|axiom)\b",src),m
        log=(target/(m+".log")).read_text("utf8")
        assert "error:" not in log and "sorryAx" not in log
    for m, stmt in (("CheapEndpoint",STATEMENT),("CheapPrintedBridge",TAIL)):
        lg=(target/(m+".log")).read_text("utf8")
        found = re.search(re.escape("'"+stmt+"' depends on axioms: [")+r"([^\]]+)\]",lg)
        assert found and {a.strip() for a in found.group(1).split(",")} == allowed
    receipt = {"theorem":STATEMENT,"statement":"For every finite triangle-free simple graph and every real nonnegative unit-mass weighting, existence of one cut of internal cost at most 1/25 implies beta<23999999/1000000000.",
               "cheap_external_inputs":[],"printed_bcl_corollary":TAIL,
               "tail_external_inputs":["BCL Theorem 1.2(b,c), expressed by PrintedBCL"],
               "version":version,"cheap_freeze":BASE,"accepted_axioms":sorted(allowed),
               "kernel":sha(REPO/"nexus_bound/.toolchains/lean-4.21.0-linux/bin/lean"),
               "replay_tool_sha256":sha(Path(__file__)), "local_evidence":target.name,
               "module_timeout_s":57,"modules":{m:{
                   "nanoseconds":int(timings[m]),"lean":sha(target/(m+".lean")),
                   "olean":sha(target/(m+".olean")),"log":sha(target/(m+".log"))} for m in MODULES}}
    canonical=LOCAL/"cheap_endpoint_lean_receipt.json"
    out=target/"receipt.json" if canonical.exists() else canonical
    out.write_bytes((json.dumps(receipt,indent=2,ensure_ascii=False)+"\n").encode())
    print(sha(out),out)
    return 0
if __name__=="__main__":
    sys.exit(main())


