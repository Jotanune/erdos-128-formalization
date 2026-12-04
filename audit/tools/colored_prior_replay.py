"""Replay the five original rational inputs to the coloured-cut reduction."""
from hashlib import file_digest, sha256
from pathlib import Path
import argparse
import importlib
import json
import os
import subprocess
import sys
import time

SUITE = Path(__file__).resolve().parents[1]
PROJECT = SUITE.parent
LAB = PROJECT / "nexus_bound"
OUT = SUITE / "build" / "colored-prior-inputs"
TARGETS = {3: "489/20000", 5: "489/20000", 7: "488999/20000000",
           8: "48899/2000000", 9: "488899/20000000"}
THREADS = {key: "1" for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS")}


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def write(path, data):
    tmp = path.with_suffix(".pending")
    tmp.write_bytes((json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())
    tmp.replace(path)


def input_name(path):
    rel = path.relative_to(PROJECT)
    return rel.as_posix()


def replay(num):
    """Run only the archived audit, with file and process guards installed before import."""
    assert not sys.flags.optimize and sys.dont_write_bytecode
    assert all(os.environ[k] == v for k, v in THREADS.items())
    paths = set()
    def observe(event, args):
        if event in ("subprocess.Popen", "os.system", "socket.connect", "sqlite3.connect", "os.remove", "os.rmdir", "os.mkdir", "os.rename"):
            raise PermissionError(f"Unneeded operation in archived audit: {event}")
        if event != "open" or not isinstance(args[0], (str, bytes, os.PathLike)):
            return
        flags = args[2]
        if flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND):
            raise PermissionError(f"Write attempted by archived audit: {args[0]}")
        path = Path(os.fsdecode(args[0])).resolve()
        if path.suffix.lower() == ".pyc" and path.is_relative_to(PROJECT):
            raise FileNotFoundError(path)
        if path.is_relative_to(PROJECT):
            rel = path.relative_to(PROJECT)
            parts = [s.lower() for s in rel.parts]
            if parts[:1] == ["nexus_region4"] or (parts[:1] == ["agent_489_boxes"] and any(s.startswith("round4_") for s in parts[1:])):
                raise PermissionError(rel)
            if path.suffix.lower() not in {".pyc",".pyd",".dll"} and path.is_file():
                paths.add(input_name(path))
    sys.addaudithook(observe)
    sys.path.insert(0,str(LAB))
    # Do not execute .pth files from another workspace.
    sys.path.append(str(LAB / ".venv/Lib/site-packages"))
    original = importlib.import_module(f"cycles.b{num:02}.audit_certificate")
    folder = Path(original.__file__).parent
    assert folder == LAB / f"cycles/b{num:02}"
    cert = json.loads((folder/"certify_receipt_formalizer.json").read_bytes())
    checks = json.loads((folder/"checks_auditor.json").read_bytes())
    assert cert["verified"] is True and cert["verification"]["verified"] is True
    assert cert["certificate"]["scope"] == cert["verification"]["scope"]
    for name,value in cert["certificate"]["lab_artifacts"].items():
        assert value == digest(LAB/name),name
    start = time.monotonic()
    evidence = json.loads(json.dumps(original.checks(),default=str))
    assert evidence and all(checks[k] == v for k,v in evidence.items()), num
    assert TARGETS[num] in json.dumps(evidence,ensure_ascii=False), num
    for module in list(sys.modules.values()):
        file = getattr(module,"__file__",None)
        if file:
            src = Path(file).resolve()
            if src.is_relative_to(PROJECT) and src.suffix == ".py" and src.is_file():
                paths.add(input_name(src))
    paths.discard(input_name(Path(__file__).resolve()))
    visited = {rel:digest(PROJECT/rel) for rel in sorted(paths)}
    record = dict(cycle=num, threshold=TARGETS[num], scope=cert["certificate"]["scope"], reader_sha256=digest(Path(__file__)), 
        checked_fields=list(evidence), evidence_sha256=sha256(json.dumps(evidence,sort_keys=True).encode()).hexdigest(),
        inputs_sha256=visited, external=cert["certificate"].get("external",cert["certificate"].get("external_lemma_L04")),
        seconds=time.monotonic()-start, provenance="original rational checks and literal receipt comparison")
    sys.stdout.buffer.write(json.dumps(record,ensure_ascii=False).encode("utf-8"))


def verify(num):
    note = json.loads((OUT/f"b{num:02}.json").read_bytes())
    assert note["cycle"] == num and note["threshold"] == TARGETS[num] and note["seconds"] > 0
    assert note.get("reader_sha256") == digest(Path(__file__))
    pinned = note["inputs_sha256"]
    for name,expected in pinned.items():
        path = (PROJECT/name).resolve()
        assert path.is_relative_to(PROJECT) and digest(path)==expected,name
    d = LAB/f"cycles/b{num:02}"
    assert all(input_name(d/name) in pinned for name in ("audit_certificate.py","checks_auditor.json","certify_receipt_formalizer.json","audit.md"))
    cert = json.loads((d/"certify_receipt_formalizer.json").read_bytes())
    checks = json.loads((d/"checks_auditor.json").read_bytes())
    data = {k:checks[k] for k in note["checked_fields"]}
    assert note["scope"] == cert["certificate"]["scope"]
    assert sha256(json.dumps(data,sort_keys=True).encode()).hexdigest()==note["evidence_sha256"]
    return note


def register():
    return {f"b{n:02}": {"threshold":v["threshold"],"scope":v["scope"],"source_files":len(v["inputs_sha256"]),
            "external":v["external"],"receipt":digest(OUT/f"b{n:02}.json")} for n in TARGETS for v in [verify(n)]}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--child",type=int,choices=TARGETS)
    parser.add_argument("--build",action="store_true")
    args=parser.parse_args()
    if args.child:
        replay(args.child)
    else:
        OUT.mkdir(exist_ok=True)
        for n in TARGETS:
            path=OUT/f"b{n:02}.json"
            if args.build:
                if path.exists():
                    try:
                        verify(n)
                        continue
                    except (AssertionError, KeyError, ValueError, OSError):
                        pass
                cmd=[sys.executable,"-B",str(Path(__file__).resolve()),"--child",str(n)]
                result=subprocess.run(cmd,cwd=SUITE,env={**os.environ,**THREADS,"PYTHONUTF8":"1","PYTHONDONTWRITEBYTECODE":"1","PYTHONOPTIMIZE":"0"},
                    stdout=subprocess.PIPE,timeout=2700,check=True)
                write(path,json.loads(result.stdout))
                print("Verified",n,flush=True)
        rows=register()
        if args.build:
            write(OUT/"index.json",rows)
        assert rows==json.loads((OUT/"index.json").read_bytes())
        print("Five original regional certificate readers and source hashes verified.")
