"""Rebuild the suite sequentially; resume at verified module boundaries."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

SUITE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SUITE / "lean_suite"))
from compile import HERE, build_order, digest

STATE = SUITE / "build/lean-rebuild.json"
LOG = SUITE / "build/lean-rebuild-logs"

def receipt(name):
    path = HERE / "receipts" / (name + ".json")
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}

def inputs(name):
    src = HERE / (name + ".lean")
    deps = re.findall(r"^import ([\w.]+)$", src.read_text(encoding="utf-8"), re.M)
    return [digest(src), {d: receipt(d).get("olean") for d in deps if (HERE / (d + ".lean")).is_file()}]

def save(state):
    tmp = STATE.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    tmp.replace(STATE)

def rebuild():
    LOG.mkdir(exist_ok=True)
    state = json.loads(STATE.read_text(encoding="utf-8")) if STATE.is_file() else {"verified": {}, "errors": {}}
    done, errors = state["verified"], state["errors"]
    if not STATE.is_file():
        # Import only successful modules from the serial invocation immediately preceding this run.
        log = (SUITE / "build/measure_env/full_rebuild.log").read_text(encoding="utf-8-sig")
        for name, elapsed in re.findall(r"^(\w+) ([0-9.]+) '", log, re.M):
            r = receipt(name)
            if r and abs(float(elapsed)-r["seconds"]) < .001 and r["olean"] == digest(HERE/(name+".olean")):
                done[name] = inputs(name)
        save(state)
    while True:
        order = build_order()
        changed = [n for n in order if not receipt(n) or
                   receipt(n)["source"] != digest(HERE / (n+".lean"))]
        for name in dict.fromkeys(changed + order):
            key = inputs(name)
            if None in key[1].values() or any(dep in errors for dep in key[1]):
                continue
            if done.get(name) == key or errors.get(name) == key:
                continue
            compiled = receipt(name)
            obj = HERE / (name + ".olean")
            if (compiled.get("local_import_sha256") == key[1] and compiled.get("source") == key[0]
                    and obj.is_file() and digest(obj) == compiled.get("olean")
                    and compiled.get("threads") == 1 and 0 < compiled["seconds"] < compiled["timeout_seconds"] <= 60
                    and "version 4.21.0," in compiled["version"]
                    and all(done.get(d) == inputs(d) and digest(HERE/(d+".olean")) == h for d,h in key[1].items())):
                errors.pop(name,None)
                done[name] = key
                save(state)
                continue
            log = LOG / (name + ".txt")
            with log.open("w", encoding="utf-8") as file:
                run = subprocess.run([sys.executable, "-B", str(HERE / "compile.py"), name],
                                     stdout=file, stderr=subprocess.STDOUT)
            if run.returncode:
                errors[name] = key
                done.pop(name, None)
            else:
                errors.pop(name, None)
                done[name] = key
            save(state)
            print(name, run.returncode, flush=True)
            break
        else:
            missing = set(order) - done.keys()
            if missing:
                raise SystemExit("Unverified modules: " + ", ".join(sorted(missing)))
            return

def adopt_only():
    """Update recovery state from immutable checked receipts, without launching Lean."""
    state = json.loads(STATE.read_bytes())
    verified, errors = state["verified"], state["errors"]
    old = set(verified)
    order = build_order()
    valid = {}
    objects = {}
    missing = []
    for name in order:
        src = HERE / (name+".lean")
        obj = src.with_suffix(".olean")
        key = inputs(name)
        rec = receipt(name)
        if not rec or not obj.is_file():
            missing.append(name)
            continue
        if key[0]!=rec.get("source") or any(d not in valid or objects[d]!=h for d,h in key[1].items()):
            missing.append(name)
            continue
        if verified.get(name)!=key and rec.get("local_import_sha256")!=key[1]:
            from lean_legacy_replay import certificate
            if not certificate(name,key):
                missing.append(name)
                continue
        if (rec["threads"]!=1 or not 0<rec["seconds"]<rec["timeout_seconds"]<=60
                or "version 4.21.0," not in rec["version"] or digest(obj)!=rec["olean"]):
            missing.append(name)
            continue
        valid[name]=key
        objects[name]=rec["olean"]
        errors.pop(name,None)
    state["verified"]=valid
    save(state)
    print(f"{len(valid)} dependency closures checked, {len(set(valid)-old)} new, {len(missing)} awaiting verified inputs.")

def refresh_unpinned():
    """Rebuild only receipts predating recording import hashes and absent from the trusted rebuild."""
    state=json.loads(STATE.read_bytes())
    for name in build_order():
        rec=receipt(name)
        if not rec or "local_import_sha256" in rec or state["verified"].get(name)==inputs(name):
            continue
        if not all((HERE/(d+".olean")).is_file() for d in inputs(name)[1]):
            continue
        if rec["source"]!=digest(HERE/(name+".lean")):
            continue
        with (LOG/(name+".txt")).open("w",encoding="utf-8") as log:
            check=subprocess.run([sys.executable,"-B",str(HERE/"compile.py"),name],stdout=log,stderr=subprocess.STDOUT)
        print(name,check.returncode,flush=True)
        if check.returncode:raise SystemExit(check.returncode)

if __name__ == "__main__":
    if sys.argv[1:]==["--refresh-unpinned"]:
        refresh_unpinned()
    elif sys.argv[1:]==["--import-receipts"]:
        adopt_only()
    elif not sys.argv[1:]:
        rebuild()
    else:
        raise SystemExit("Available option: --import-receipts")

